cmake_minimum_required(VERSION 3.21)

project(Lerc
        DESCRIPTION "Limited Error Raster Compression"
        HOMEPAGE_URL "https://github.com/Esri/lerc"
        VERSION 4.3.1) # Keep in sync with Lerc_c_api.h

include(GNUInstallDirs)

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_C_STANDARD 17)

file(GLOB SOURCES
    "src/LercLib/*"
    "src/LercLib/Lerc1Decode/*"
    "src/LercLib/include/*"
)

# Make an option, defaulting to shared libs, but allow -DBUILD_SHARED_LIBS=OFF
option (BUILD_SHARED_LIBS "Build shared libraries (set to OFF to build static libs)" ON)

set(LERC_LIB_SOURCES ${SOURCES})
if(WIN32 AND BUILD_SHARED_LIBS)
    enable_language(RC)
    list(APPEND SOURCES "build/windows/MS_VS2026/Lerc/Lerc.rc")
endif()

# If no SHARED or STATIC is specified explicitly, add_library will honor BUILD_SHARED_LIBS
add_library(Lerc ${SOURCES})

target_include_directories(Lerc
    PUBLIC
        $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/src/LercLib/include>
        $<INSTALL_INTERFACE:${CMAKE_INSTALL_INCLUDEDIR}>
)

set_target_properties(Lerc
    PROPERTIES
    PUBLIC_HEADER "src/LercLib/include/Lerc_types.h;src/LercLib/include/Lerc_c_api.h")

if(BUILD_SHARED_LIBS)
    set_target_properties(Lerc
        PROPERTIES
        SOVERSION ${CMAKE_PROJECT_VERSION_MAJOR}
        DEFINE_SYMBOL LERC_EXPORTS)
else()
    target_compile_definitions(Lerc PUBLIC LERC_STATIC)
endif()

if(CMAKE_CXX_COMPILER_ID MATCHES "GNU|Clang")
    target_compile_options(Lerc PRIVATE -Wall -Wextra)
endif()

install(
    TARGETS Lerc
    LIBRARY DESTINATION ${CMAKE_INSTALL_LIBDIR}
    RUNTIME DESTINATION ${CMAKE_INSTALL_BINDIR}
    ARCHIVE DESTINATION ${CMAKE_INSTALL_LIBDIR}
    PUBLIC_HEADER DESTINATION ${CMAKE_INSTALL_INCLUDEDIR}
)

# Handle both absolute paths (e.g. NixOS) and relative for a relocatable package
if(IS_ABSOLUTE "${CMAKE_INSTALL_INCLUDEDIR}")
    set(LERC_PC_INCLUDEDIR "${CMAKE_INSTALL_INCLUDEDIR}")
else()
    set(LERC_PC_INCLUDEDIR "\${prefix}/${CMAKE_INSTALL_INCLUDEDIR}")
endif()
if(IS_ABSOLUTE "${CMAKE_INSTALL_LIBDIR}")
    set(LERC_PC_LIBDIR "${CMAKE_INSTALL_LIBDIR}")
else()
    set(LERC_PC_LIBDIR "\${exec_prefix}/${CMAKE_INSTALL_LIBDIR}")
endif()

# Configure and install pkgconfig file
configure_file(Lerc.pc.in ${CMAKE_CURRENT_BINARY_DIR}/Lerc.pc @ONLY)
install(FILES ${CMAKE_CURRENT_BINARY_DIR}/Lerc.pc
        DESTINATION ${CMAKE_INSTALL_LIBDIR}/pkgconfig)

option(LERC_ENABLE_COVERAGE "Enable code coverage instrumentation (GCC/Clang)" OFF)
option(LERC_ENABLE_CLANG_TIDY "Enable clang-tidy static analysis during build" OFF)
option(LERC_BUILD_TESTS "Build LERC unit tests" OFF)

if(LERC_ENABLE_CLANG_TIDY)
    find_program(LERC_CLANG_TIDY_EXE NAMES clang-tidy-22 clang-tidy)
    if(NOT LERC_CLANG_TIDY_EXE)
        message(FATAL_ERROR "LERC_ENABLE_CLANG_TIDY is ON but clang-tidy-22 or clang-tidy was not found.")
    endif()
    set_target_properties(Lerc PROPERTIES CXX_CLANG_TIDY "${LERC_CLANG_TIDY_EXE}")
endif()

if(LERC_ENABLE_COVERAGE)
    if(CMAKE_CXX_COMPILER_ID MATCHES "GNU|Clang")
        target_compile_options(Lerc PRIVATE --coverage)
        target_link_options(Lerc PUBLIC $<BUILD_INTERFACE:--coverage>)
    else()
        message(WARNING "LERC_ENABLE_COVERAGE is only supported for GCC and Clang compilers.")
    endif()
endif()

if(LERC_BUILD_TESTS)
    enable_testing()
    find_package(Threads REQUIRED)
    find_package(GTest QUIET)
    if(NOT GTest_FOUND)
        include(FetchContent)
        FetchContent_Declare(
            googletest
            GIT_REPOSITORY https://github.com/google/googletest.git
            GIT_TAG v1.17.0
            GIT_SHALLOW TRUE
        )
        set(gtest_force_shared_crt ON CACHE BOOL "" FORCE)
        set(INSTALL_GTEST OFF CACHE BOOL "" FORCE)
        FetchContent_MakeAvailable(googletest)
    endif()

    include(GoogleTest)

    if(WIN32 AND BUILD_SHARED_LIBS)
        add_library(Lerc_internal STATIC ${LERC_LIB_SOURCES})
        target_include_directories(Lerc_internal
            PUBLIC
                ${CMAKE_CURRENT_SOURCE_DIR}/src/LercLib/include
        )
        target_compile_definitions(Lerc_internal PUBLIC LERC_STATIC)
        if(CMAKE_CXX_COMPILER_ID MATCHES "GNU|Clang")
            target_compile_options(Lerc_internal PRIVATE -Wall -Wextra)
        endif()
        if(LERC_ENABLE_CLANG_TIDY)
            set_target_properties(Lerc_internal PROPERTIES CXX_CLANG_TIDY "${LERC_CLANG_TIDY_EXE}")
        endif()
        if(LERC_ENABLE_COVERAGE AND CMAKE_CXX_COMPILER_ID MATCHES "GNU|Clang")
            target_compile_options(Lerc_internal PRIVATE --coverage)
            target_link_options(Lerc_internal PUBLIC $<BUILD_INTERFACE:--coverage>)
        endif()
        set(LERC_INTERNAL_TEST_LIB Lerc_internal)
    else()
        set(LERC_INTERNAL_TEST_LIB Lerc)
    endif()

    function(lerc_add_gtest target_name source_file)
        cmake_parse_arguments(ARG "PRIVATE_HEADERS" "" "" ${ARGN})
        add_executable(${target_name} ${source_file})
        target_include_directories(${target_name}
            PRIVATE
                ${CMAKE_CURRENT_SOURCE_DIR}/src/LercTest
        )
        if(ARG_PRIVATE_HEADERS)
            target_include_directories(${target_name}
                PRIVATE
                    ${CMAKE_CURRENT_SOURCE_DIR}/src/LercLib
            )
            target_link_libraries(${target_name} PRIVATE ${LERC_INTERNAL_TEST_LIB})
        else()
            target_link_libraries(${target_name} PRIVATE Lerc)
        endif()
        target_compile_features(${target_name} PRIVATE cxx_std_20)
        set_target_properties(${target_name} PROPERTIES
            CXX_STANDARD_REQUIRED ON
            CXX_EXTENSIONS OFF
        )
        if(CMAKE_CXX_COMPILER_ID MATCHES "GNU|Clang")
            target_compile_options(${target_name} PRIVATE -Wall -Wextra)
        endif()
        if(LERC_ENABLE_CLANG_TIDY)
            set_target_properties(${target_name} PROPERTIES CXX_CLANG_TIDY "${LERC_CLANG_TIDY_EXE}")
        endif()
        if(LERC_ENABLE_COVERAGE AND CMAKE_CXX_COMPILER_ID MATCHES "GNU|Clang")
            target_compile_options(${target_name} PRIVATE --coverage)
        endif()
        target_link_libraries(${target_name}
            PRIVATE
                GTest::gtest_main
                Threads::Threads
        )
        gtest_discover_tests(${target_name})
    endfunction()

    lerc_add_gtest(Lerc_c_api_impl_test src/LercTest/Lerc_c_api_impl.cpp)
    lerc_add_gtest(BitMask_test src/LercTest/BitMask_test.cpp PRIVATE_HEADERS)
    lerc_add_gtest(BitStuffer2_test src/LercTest/BitStuffer2_test.cpp PRIVATE_HEADERS)
    lerc_add_gtest(Huffman_test src/LercTest/Huffman_test.cpp PRIVATE_HEADERS)
    lerc_add_gtest(Lerc2_test src/LercTest/Lerc2_test.cpp PRIVATE_HEADERS)
    lerc_add_gtest(Lerc_test src/LercTest/Lerc_test.cpp PRIVATE_HEADERS)
    lerc_add_gtest(RLE_test src/LercTest/RLE_test.cpp PRIVATE_HEADERS)
    lerc_add_gtest(fpl_Compression_test src/LercTest/fpl_Compression_test.cpp PRIVATE_HEADERS)
    lerc_add_gtest(fpl_EsriHuffman_test src/LercTest/fpl_EsriHuffman_test.cpp PRIVATE_HEADERS)
    lerc_add_gtest(fpl_Lerc2Ext_test src/LercTest/fpl_Lerc2Ext_test.cpp PRIVATE_HEADERS)
    lerc_add_gtest(fpl_Predictor_test src/LercTest/fpl_Predictor_test.cpp PRIVATE_HEADERS)
    lerc_add_gtest(fpl_UnitTypes_test src/LercTest/fpl_UnitTypes_test.cpp PRIVATE_HEADERS)
    lerc_add_gtest(BitStuffer_test src/LercTest/Lerc1Decode/BitStuffer_test.cpp PRIVATE_HEADERS)
    lerc_add_gtest(CntZImage_test src/LercTest/Lerc1Decode/CntZImage_test.cpp PRIVATE_HEADERS)
    lerc_add_gtest(TImage_test src/LercTest/Lerc1Decode/TImage_test.cpp PRIVATE_HEADERS)
endif()
