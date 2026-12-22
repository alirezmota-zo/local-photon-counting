import LeanChecker
open Lean

#eval do
  for m in ["LocalSwitch", "ShearModes", "PhotonLaw", "FixedParity", "Reflections", "VectorOrbits", "OrbitCounts", "Links", "Marginals", "ShiftCycle", "CycleFactor", "Extremes", "RingEntropy", "Skew", "TiltGap", "Repeat", "Blind", "Network", "Thermal", "SpectralIntegral", "ParityGap", "GroupGap", "TestFlag", "AdaptedBasis", "Spectra", "WalkMoments", "LogTail", "EntropyBound", "ProductLift", "Bridge", "Representatives", "RowEstimate", "TensorRows", "Restriction", "Compression", "Leakage", "Sector", "Existence", "PhotonPair", "PhotonRisk", "PhotonRobust", "Partition", "PartitionSign", "EntropyDelete", "SignBarrier", "Minors", "MinorBarrier", "Projection", "BlockDet", "Four", "OpticalLimit", "Vacuum", "VonUpper", "Winding", "CountingGap", "PolynomialScale", "SchurStep", "SchurProbe", "ProbePositive", "ThreeVacuum", "Cube", "CubeWalsh", "CubeBounds"] do
    IO.println s!"Replaying {m}"
    replayFromImports m.toName
  IO.println "All 63 modules passed LeanChecker.replayFromImports."
