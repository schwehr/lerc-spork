#ifndef RS_LERC_API_H
#define RS_LERC_API_H

#ifdef __cplusplus
extern "C" {
#endif

typedef unsigned int lerc_status;

lerc_status rs_lerc_computeCompressedSize(
    const void* pData, unsigned int dataType, int nDepth, int nCols, int nRows,
    int nBands, int nMasks, const unsigned char* pValidBytes, double maxZErr,
    unsigned int* numBytes);

lerc_status rs_lerc_encode(
    const void* pData, unsigned int dataType, int nDepth, int nCols, int nRows,
    int nBands, int nMasks, const unsigned char* pValidBytes, double maxZErr,
    unsigned char* pOutBuffer, unsigned int outBufferSize,
    unsigned int* nBytesWritten);

lerc_status rs_lerc_computeCompressedSizeForVersion(
    const void* pData, int codecVersion, unsigned int dataType, int nDepth,
    int nCols, int nRows, int nBands, int nMasks,
    const unsigned char* pValidBytes, double maxZErr, unsigned int* numBytes);

lerc_status rs_lerc_encodeForVersion(
    const void* pData, int codecVersion, unsigned int dataType, int nDepth,
    int nCols, int nRows, int nBands, int nMasks,
    const unsigned char* pValidBytes, double maxZErr,
    unsigned char* pOutBuffer, unsigned int outBufferSize,
    unsigned int* nBytesWritten);

lerc_status rs_lerc_getBlobInfo(
    const unsigned char* pLercBlob, unsigned int blobSize,
    unsigned int* infoArray, double* dataRangeArray, int infoArraySize,
    int dataRangeArraySize);

lerc_status rs_lerc_getDataRanges(
    const unsigned char* pLercBlob, unsigned int blobSize, int nDepth,
    int nBands, double* pMins, double* pMaxs);

lerc_status rs_lerc_decode(
    const unsigned char* pLercBlob, unsigned int blobSize, int nMasks,
    unsigned char* pValidBytes, int nDepth, int nCols, int nRows, int nBands,
    unsigned int dataType, void* pData);

lerc_status rs_lerc_decodeToDouble(
    const unsigned char* pLercBlob, unsigned int blobSize, int nMasks,
    unsigned char* pValidBytes, int nDepth, int nCols, int nRows, int nBands,
    double* pData);

lerc_status rs_lerc_computeCompressedSize_4D(
    const void* pData, unsigned int dataType, int nDepth, int nCols, int nRows,
    int nBands, int nMasks, const unsigned char* pValidBytes, double maxZErr,
    unsigned int* numBytes, const unsigned char* pUsesNoData,
    const double* noDataValues);

lerc_status rs_lerc_encode_4D(
    const void* pData, unsigned int dataType, int nDepth, int nCols, int nRows,
    int nBands, int nMasks, const unsigned char* pValidBytes, double maxZErr,
    unsigned char* pOutBuffer, unsigned int outBufferSize,
    unsigned int* nBytesWritten, const unsigned char* pUsesNoData,
    const double* noDataValues);

lerc_status rs_lerc_decode_4D(
    const unsigned char* pLercBlob, unsigned int blobSize, int nMasks,
    unsigned char* pValidBytes, int nDepth, int nCols, int nRows, int nBands,
    unsigned int dataType, void* pData, unsigned char* pUsesNoData,
    double* noDataValues);

lerc_status rs_lerc_decodeToDouble_4D(
    const unsigned char* pLercBlob, unsigned int blobSize, int nMasks,
    unsigned char* pValidBytes, int nDepth, int nCols, int nRows, int nBands,
    double* pData, unsigned char* pUsesNoData, double* noDataValues);

#ifdef __cplusplus
}
#endif

#endif  // RS_LERC_API_H
