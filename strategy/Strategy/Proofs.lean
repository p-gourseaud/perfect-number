module

-- Socle canonique, outil cyclotomique, p-adique, Eisenstein et *abc* multi-composantes
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.EulerExponent
public import Strategy.Proofs.CyclotomicAndGraph
public import Strategy.Proofs.RadicalAndSpoof
public import Strategy.Proofs.MultiComponentABC
public import Strategy.Proofs.NagellLjunggren
public import Strategy.Proofs.PadicLogarithms
public import Strategy.Proofs.CyclotomicValuations
public import Strategy.Proofs.EisensteinDescent
public import Strategy.Proofs.CyclotomicReciprocityAndPurePower

-- Axe 5 : Bande étroite de Dris, indice d'abondance et réductions de verrous
public import Strategy.Proofs.DrisAndIndex
public import Strategy.Proofs.DrisNarrowBandABC
public import Strategy.Proofs.IndexBounds
public import Strategy.Proofs.IndexABC
public import Strategy.Proofs.DrisNarrowBandTight
public import Strategy.Proofs.AlphaGeFiveStructure
public import Strategy.Proofs.SmallEulerPowerBounds
public import Strategy.Proofs.ResidualLocksTight

-- Axe 4 : Minorations (`ω(n) ≥ 6`, `n ≥ 10^17`, `m ≥ 984555`), Grün, Zelinsky–Roberts & régime radical
public import Strategy.Proofs.GrunAndMinFac
public import Strategy.Proofs.ZelinskyAndRoberts
public import Strategy.Proofs.SteuerwaldExtended
public import Strategy.Proofs.EvenExponentsObstructions
public import Strategy.Proofs.EvenExponentsTight
public import Strategy.Proofs.OmegaSixAndLowerBound
public import Strategy.Proofs.OmegaSixBase
public import Strategy.Proofs.OmegaSixRegimes
public import Strategy.Proofs.OmegaSixComplete
public import Strategy.Proofs.OmegaSixLowerBoundTight
public import Strategy.Proofs.RadicalRegimeCore
public import Strategy.Proofs.RadicalRegimeTight

-- Axe 3 : Exposants uniformes de Kanold (`e ∉ {5, 10, 12, 16, 17, 25, 31, 34, 49, 62}`)
public import Strategy.Proofs.KanoldUniformExponents
public import Strategy.Proofs.KanoldUniformExponentsV2
public import Strategy.Proofs.KanoldUniformExponentsV3

-- Axe 1 : Verrou B (`5 ≤ α`, `m < p ^ α`)
public import Strategy.Proofs.LockBFactorization
public import Strategy.Proofs.LockBTightBounds
public import Strategy.Proofs.LockBAlphaFiveAndPadicTight
public import Strategy.Proofs.LockBAlphaFiveJointRadical
public import Strategy.Proofs.LockBGeneralAlphaDeep
public import Strategy.Proofs.LockBProductMiracleAndVoletA

-- Axe 2 : Verrou C (`p ^ α < m`, `ω(d) = 2`, `ω(d) = 3`, `ω(d) ≥ 3`, `JointRadicalBound`)
public import Strategy.Proofs.LockCAlphaOneStrata
public import Strategy.Proofs.LockCStrataTight
public import Strategy.Proofs.LockCOmegaTwoDeep
public import Strategy.Proofs.LockCOmegaTwoComplete
public import Strategy.Proofs.LockCOmegaGeThreeDeep
public import Strategy.Proofs.LockCOmegaGeThreeTight
public import Strategy.Proofs.LockCJointRadical
public import Strategy.Proofs.LockCEoThreeFourTight
public import Strategy.Proofs.LockCEoGeThreeComplete
public import Strategy.Proofs.LockCEoTwoComplete
public import Strategy.Proofs.LockCEoOneCore
public import Strategy.Proofs.LockCEoOneAllKComplete
public import Strategy.Proofs.LockCEoOneGOneVoletADeep
public import Strategy.Proofs.LockCEoOneOmegaThreeVoletAComplete
public import Strategy.Proofs.LockCEoOneOmegaThreeMod3Eq2
public import Strategy.Proofs.LockCEoOneOmegaThreeCompleteV10
public import Strategy.Proofs.LockCEoOneOmegaThreeB5Bounds
public import Strategy.Proofs.LockCEoOneOmegaThreeB5Complete
public import Strategy.Proofs.LockCOmegaThreeEoFourComplete
public import Strategy.Proofs.LockCOmegaThreeEoThreeAndSector2
public import Strategy.Proofs.LockCOmegaThreeEoFourAllQ0Complete

-- Synthèse maîtresse unifiée (Volets 0, A, B, C & D)
public import Strategy.Proofs.AssemblyStatus
