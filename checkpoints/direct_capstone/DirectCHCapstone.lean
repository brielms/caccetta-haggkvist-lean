import checkpoints.direct_capstone.DirectCH.Primitives
import checkpoints.direct_capstone.DirectCH.Obstructions
import checkpoints.direct_capstone.DirectCH.PruningBlowup
import checkpoints.direct_capstone.DirectCH.StructuredClasses
import checkpoints.direct_capstone.DirectCH.SeymourSupport
import checkpoints.direct_capstone.DirectCH.SeymourExpansion
import checkpoints.direct_capstone.DirectCH.SeymourReach
import checkpoints.direct_capstone.DirectCH.CH3SmallR
import checkpoints.direct_capstone.DirectCH.PhiFunctional
import checkpoints.direct_capstone.DirectCH.PhiVectorSPN
import checkpoints.direct_capstone.DirectCH.SliceNonedgeSPN
import checkpoints.direct_capstone.DirectCH.NonedgeThinning
import checkpoints.direct_capstone.DirectCH.NonedgeSPN
import checkpoints.direct_capstone.DirectCH.CriticalCore
import checkpoints.direct_capstone.DirectCH.PairedCuts
import checkpoints.direct_capstone.DirectCH.ArcCoupling
import checkpoints.direct_capstone.DirectCH.CycleExterior
import checkpoints.direct_capstone.DirectCH.CycleContacts
import checkpoints.direct_capstone.DirectCH.CyclePartition
import checkpoints.direct_capstone.DirectCH.SpectralEngine
import checkpoints.direct_capstone.DirectCH.EllipsoidObstruction
import checkpoints.direct_capstone.DirectCH.BoundaryCertificate
import checkpoints.direct_capstone.DirectCH.BoundaryChains
import checkpoints.direct_capstone.DirectCH.SharpTwo
import checkpoints.direct_capstone.DirectCH.CycleEquality
import checkpoints.direct_capstone.DirectCH.CrossRigidity
import checkpoints.direct_capstone.DirectCH.CyclePair
import checkpoints.direct_capstone.DirectCH.PairPrices
import checkpoints.direct_capstone.DirectCH.SmallContacts
import checkpoints.direct_capstone.DirectCH.TwoCycleCosts
import checkpoints.direct_capstone.DirectCH.ExteriorBeyond
import checkpoints.direct_capstone.DirectCH.DisjointClosure
import checkpoints.direct_capstone.DirectCH.PositiveChains
import checkpoints.direct_capstone.DirectCH.CubicFork
import checkpoints.direct_capstone.DirectCH.ChainCharge
import checkpoints.direct_capstone.DirectCH.ForkShape
import checkpoints.direct_capstone.DirectCH.ForkUnique
import checkpoints.direct_capstone.DirectCH.ForkSaving
import checkpoints.direct_capstone.DirectCH.ForkThree
import checkpoints.direct_capstone.DirectCH.DoubleBoundary
import checkpoints.direct_capstone.DirectCH.UnitCap
import checkpoints.direct_capstone.DirectCH.SuccessorCover
import checkpoints.direct_capstone.DirectCH.BlockCovers
import checkpoints.direct_capstone.DirectCH.ExteriorOrder
import checkpoints.direct_capstone.DirectCH.Bypass
import checkpoints.direct_capstone.DirectCH.UnitLoads
import checkpoints.direct_capstone.DirectCH.LoadGeometry
import checkpoints.direct_capstone.DirectCH.PairBypass
import checkpoints.direct_capstone.DirectCH.ExactSupport
import checkpoints.direct_capstone.DirectCH.PriorCutoff
import checkpoints.direct_capstone.DirectCH.LoadRigidity
import checkpoints.direct_capstone.DirectCH.VisitBound
import checkpoints.direct_capstone.DirectCH.CycleConcentration
import checkpoints.direct_capstone.DirectCH.InverseCuts
import checkpoints.direct_capstone.DirectCH.ConeSigns
import checkpoints.direct_capstone.DirectCH.InverseSign
import checkpoints.direct_capstone.DirectCH.CycleCoverParity
import checkpoints.direct_capstone.DirectCH.LoadExterior
import checkpoints.direct_capstone.DirectCH.IndependentPair
import checkpoints.direct_capstone.DirectCH.SeymourPressure
import checkpoints.direct_capstone.DirectCH.SeymourLayers
import checkpoints.direct_capstone.DirectCH.ShiftInverse
import checkpoints.direct_capstone.DirectCH.OppositeBanks
import checkpoints.direct_capstone.DirectCH.BankDistribution
import checkpoints.direct_capstone.DirectCH.ShiftMinimal
import checkpoints.direct_capstone.DirectCH.SquareMass
import checkpoints.direct_capstone.DirectCH.SquareFamily
import checkpoints.direct_capstone.DirectCH.SquareReturns
import checkpoints.direct_capstone.DirectCH.SeymourClones
import checkpoints.direct_capstone.DirectCH.CommonCuts
import checkpoints.direct_capstone.DirectCH.TiedNeighborhoods
import checkpoints.direct_capstone.DirectCH.TiedParents
import checkpoints.direct_capstone.DirectCH.TiedRotation
import checkpoints.direct_capstone.DirectCH.TiedRigidity
import checkpoints.direct_capstone.DirectCH.TiedOrientation
import checkpoints.direct_capstone.DirectCH.TiedClosure
import checkpoints.direct_capstone.DirectCH.TiedGaps
import checkpoints.direct_capstone.DirectCH.TiedLift
import checkpoints.direct_capstone.DirectCH.TiedPartition
import checkpoints.direct_capstone.DirectCH.TiedSpread
import checkpoints.direct_capstone.DirectCH.TiedNested
import checkpoints.direct_capstone.DirectCH.TiedPrime
import checkpoints.direct_capstone.DirectCH.TiedQuotient
import checkpoints.direct_capstone.DirectCH.SeymourCuts
import checkpoints.direct_capstone.DirectCH.SeymourCutTies
import checkpoints.direct_capstone.DirectCH.SeymourDefects
import checkpoints.direct_capstone.DirectCH.Contact
import checkpoints.direct_capstone.DirectCH.ContactShape
import checkpoints.direct_capstone.DirectCH.ContactBands
import checkpoints.direct_capstone.DirectCH.ContactZone
import checkpoints.direct_capstone.DirectCH.ContactRepair
import checkpoints.direct_capstone.DirectCH.ContactAssign
import checkpoints.direct_capstone.DirectCH.ContactInheritance
import checkpoints.direct_capstone.DirectCH.ContactWindow
import checkpoints.direct_capstone.DirectCH.ContactParents
import checkpoints.direct_capstone.DirectCH.ContactProjection
import checkpoints.direct_capstone.DirectCH.ContactLift
import checkpoints.direct_capstone.DirectCH.SeymourSquares
import checkpoints.direct_capstone.DirectCH.ContactLaw
import checkpoints.direct_capstone.DirectCH.ContactCell
import checkpoints.direct_capstone.DirectCH.ContactQuotient
import checkpoints.direct_capstone.DirectCH.ContactClassification
import checkpoints.direct_capstone.DirectCH.ContactPrimitive
import checkpoints.direct_capstone.DirectCH.ContactOrbit
import checkpoints.direct_capstone.DirectCH.ContactCycle
import checkpoints.direct_capstone.DirectCH.ContactSinks
import checkpoints.direct_capstone.DirectCH.ContactDeletion
import checkpoints.direct_capstone.DirectCH.SeymourMaxCut
import checkpoints.direct_capstone.DirectCH.SeymourLocal
import checkpoints.direct_capstone.DirectCH.ContactBalance
import checkpoints.direct_capstone.DirectCH.ContactFamily
import checkpoints.direct_capstone.DirectCH.ContactModule
import checkpoints.direct_capstone.DirectCH.SeymourCommon
import checkpoints.direct_capstone.DirectCH.SeymourSetCuts
import checkpoints.direct_capstone.DirectCH.ContactClosure
import checkpoints.direct_capstone.DirectCH.ContactCertificate
import checkpoints.direct_capstone.DirectCH.ContactWeighted
import checkpoints.direct_capstone.DirectCH.ContactExtremal
import checkpoints.direct_capstone.DirectCH.ContactReweight
import checkpoints.direct_capstone.DirectCH.ContactRegular
import checkpoints.direct_capstone.DirectCH.ContactSaddle
import checkpoints.direct_capstone.DirectCH.ContactBlock
import checkpoints.direct_capstone.DirectCH.ContactBlocks
import checkpoints.direct_capstone.DirectCH.ContactBand
import checkpoints.direct_capstone.DirectCH.ContactLast
import checkpoints.direct_capstone.DirectCH.ContactSpan
import checkpoints.direct_capstone.DirectCH.ContactPair
import checkpoints.direct_capstone.DirectCH.ContactCharge
import checkpoints.direct_capstone.DirectCH.ContactTally
import checkpoints.direct_capstone.DirectCH.ContactRestrict
import checkpoints.direct_capstone.DirectCH.ContactLocate
import checkpoints.direct_capstone.DirectCH.ContactZeros
import checkpoints.direct_capstone.DirectCH.PathCuts
import checkpoints.direct_capstone.DirectCH.PathPrune
import checkpoints.direct_capstone.DirectCH.PathLift
import checkpoints.direct_capstone.DirectCH.PathRows
import checkpoints.direct_capstone.DirectCH.PathInteger
import checkpoints.direct_capstone.DirectCH.PathWeighted
import checkpoints.direct_capstone.DirectCH.PathReverse
import checkpoints.direct_capstone.DirectCH.PathClose
import checkpoints.direct_capstone.DirectCH.PathBalance
import checkpoints.direct_capstone.DirectCH.PathLiteral
import checkpoints.direct_capstone.DirectCH.PathFirst
import checkpoints.direct_capstone.DirectCH.PathCorners
import checkpoints.direct_capstone.DirectCH.PathCost
import checkpoints.direct_capstone.DirectCH.PathTags
import checkpoints.direct_capstone.DirectCH.PathRatio
import checkpoints.direct_capstone.DirectCH.PathLocal
import checkpoints.direct_capstone.DirectCH.PathCubic
import checkpoints.direct_capstone.DirectCH.PathDegree
import checkpoints.direct_capstone.DirectCH.SquareRate
import checkpoints.direct_capstone.DirectCH.SquarePrice
import checkpoints.direct_capstone.DirectCH.SquareRoute
import checkpoints.direct_capstone.DirectCH.SquareEnergy
import checkpoints.direct_capstone.DirectCH.SquareOpposite
import checkpoints.direct_capstone.DirectCH.SquareBand
import checkpoints.direct_capstone.DirectCH.SquarePlan
import checkpoints.direct_capstone.DirectCH.SquareInverse
import checkpoints.direct_capstone.DirectCH.SquareClose
import checkpoints.direct_capstone.DirectCH.TransportCuts
import checkpoints.direct_capstone.DirectCH.TransportCover
import checkpoints.direct_capstone.DirectCH.TransportAffinity
import checkpoints.direct_capstone.DirectCH.TransportBand
import checkpoints.direct_capstone.DirectCH.TransportDegree
import checkpoints.direct_capstone.DirectCH.TransportSum
import checkpoints.direct_capstone.DirectCH.TransportWalk
import checkpoints.direct_capstone.DirectCH.TransportMinimum
import checkpoints.direct_capstone.DirectCH.TransportOptimum
import checkpoints.direct_capstone.DirectCH.TransportDefect
import checkpoints.direct_capstone.DirectCH.TransportStable
import checkpoints.direct_capstone.DirectCH.TransportReversal
import checkpoints.direct_capstone.DirectCH.TransportMove
import checkpoints.direct_capstone.DirectCH.TransportEleven
import checkpoints.direct_capstone.DirectCH.TransportMix
import checkpoints.direct_capstone.DirectCH.TransportEndpoints
import checkpoints.direct_capstone.DirectCH.TransportVariance
import checkpoints.direct_capstone.DirectCH.TransportPrime
import checkpoints.direct_capstone.DirectCH.TransportFloor
import checkpoints.direct_capstone.DirectCH.TransportFlow
import checkpoints.direct_capstone.DirectCH.TransportQuote
import checkpoints.direct_capstone.DirectCH.TransportPressure
import checkpoints.direct_capstone.DirectCH.TransportIteration
import checkpoints.direct_capstone.DirectCH.TransportOrbit
import checkpoints.direct_capstone.DirectCH.TransportJoint
import checkpoints.direct_capstone.DirectCH.TransportLimit
import checkpoints.direct_capstone.DirectCH.TransportLoads
import checkpoints.direct_capstone.DirectCH.TransportRadius
import checkpoints.direct_capstone.DirectCH.TransportMaximin
import checkpoints.direct_capstone.DirectCH.TransportCompare
import checkpoints.direct_capstone.DirectCH.TransportThreshold
import checkpoints.direct_capstone.DirectCH.TransportRepeat
import checkpoints.direct_capstone.DirectCH.CrossCut
import checkpoints.direct_capstone.DirectCH.CrossPayment
import checkpoints.direct_capstone.DirectCH.CrossOverlap
import checkpoints.direct_capstone.DirectCH.CrossDiscount
import checkpoints.direct_capstone.DirectCH.CrossCover
import checkpoints.direct_capstone.DirectCH.CrossCollision
import checkpoints.direct_capstone.DirectCH.CrossExterior
import checkpoints.direct_capstone.DirectCH.CrossPivot
import checkpoints.direct_capstone.DirectCH.CrossSuffix
import checkpoints.direct_capstone.DirectCH.CrossThreshold
import checkpoints.direct_capstone.DirectCH.CrossLinks
import checkpoints.direct_capstone.DirectCH.CrossThree
import checkpoints.direct_capstone.DirectCH.CrossTwenty
import checkpoints.direct_capstone.DirectCH.CrossParity
import checkpoints.direct_capstone.DirectCH.CrossBandCheck
import checkpoints.direct_capstone.DirectCH.CrossRefutation
import checkpoints.direct_capstone.DirectCH.PoolContraction
import checkpoints.direct_capstone.DirectCH.PoolHall
import checkpoints.direct_capstone.DirectCH.PoolDual
import checkpoints.direct_capstone.DirectCH.PoolDeletion
import checkpoints.direct_capstone.DirectCH.PoolThree
import checkpoints.direct_capstone.DirectCH.RankProfile
import checkpoints.direct_capstone.DirectCH.RankCross
import checkpoints.direct_capstone.DirectCH.RankArea
import checkpoints.direct_capstone.DirectCH.RankSlots
import checkpoints.direct_capstone.DirectCH.RankWalk
import checkpoints.direct_capstone.DirectCH.RankRepeat
import checkpoints.direct_capstone.DirectCH.RankMidpoint
import checkpoints.direct_capstone.DirectCH.RankBlocks
import checkpoints.direct_capstone.DirectCH.RankLiteral
import checkpoints.direct_capstone.DirectCH.GapMinimum
import checkpoints.direct_capstone.DirectCH.GapDirection
import checkpoints.direct_capstone.DirectCH.GapPrices
import checkpoints.direct_capstone.DirectCH.GapLinked
import checkpoints.direct_capstone.DirectCH.GapFloor
import checkpoints.direct_capstone.DirectCH.GapLiteral
import checkpoints.direct_capstone.DirectCH.GapMultiplier
import checkpoints.direct_capstone.DirectCH.GapAllowance
import checkpoints.direct_capstone.DirectCH.GapOpposite
import checkpoints.direct_capstone.DirectCH.GapCap
import checkpoints.direct_capstone.DirectCH.GapSupport
import checkpoints.direct_capstone.DirectCH.GapDensity
import checkpoints.direct_capstone.DirectCH.AdaptiveLocal
import checkpoints.direct_capstone.DirectCH.AdaptiveFrame
import checkpoints.direct_capstone.DirectCH.AdaptiveParents
import checkpoints.direct_capstone.DirectCH.AdaptivePrice
import checkpoints.direct_capstone.DirectCH.AdaptiveGain
import checkpoints.direct_capstone.DirectCH.AdaptiveMoment
import checkpoints.direct_capstone.DirectCH.AdaptiveRow
import checkpoints.direct_capstone.DirectCH.AdaptiveScalar
import checkpoints.direct_capstone.DirectCH.AdaptiveSum
import checkpoints.direct_capstone.DirectCH.AdaptiveDensity
import checkpoints.direct_capstone.DirectCH.Reciprocal
import checkpoints.direct_capstone.DirectCH.RadiusShortcut
import checkpoints.direct_capstone.DirectCH.RadiusPeel
import checkpoints.direct_capstone.DirectCH.RadiusColumns
import checkpoints.direct_capstone.DirectCH.RadiusPrice
import checkpoints.direct_capstone.DirectCH.RadiusRates
import checkpoints.direct_capstone.DirectCH.RadiusLog
import checkpoints.direct_capstone.DirectCH.RadiusGrowth
import checkpoints.direct_capstone.DirectCH.RadiusGirth
import checkpoints.direct_capstone.DirectCH.ArcBalls
import checkpoints.direct_capstone.DirectCH.ArcBoundary
import checkpoints.direct_capstone.DirectCH.SignedSlice
import checkpoints.direct_capstone.DirectCH.AlignedScalar
import checkpoints.direct_capstone.DirectCH.AlignedVector
import checkpoints.direct_capstone.DirectCH.AlignedClosure
import checkpoints.direct_capstone.DirectCH.AlignedClosed
import checkpoints.direct_capstone.DirectCH.CorrectedScalar
import checkpoints.direct_capstone.DirectCH.NonedgeEnergy
import checkpoints.direct_capstone.DirectCH.EnergyComparison
import checkpoints.direct_capstone.DirectCH.EnergyClosure
import checkpoints.direct_capstone.DirectCH.NonedgeCirculant
import checkpoints.direct_capstone.DirectCH.IntervalPacking
import checkpoints.direct_capstone.DirectCH.NonedgePacking
import checkpoints.direct_capstone.DirectCH.PairEnergy
import checkpoints.direct_capstone.DirectCH.EnergySubstitution
import checkpoints.direct_capstone.DirectCH.VectorPacking
import checkpoints.direct_capstone.DirectCH.EnergyBlocks
import checkpoints.direct_capstone.DirectCH.TriangleFreeEnergy
import checkpoints.direct_capstone.DirectCH.EnergyVectors
import checkpoints.direct_capstone.DirectCH.EnergyDirection
import checkpoints.direct_capstone.DirectCH.EnergyDescent
import checkpoints.direct_capstone.DirectCH.EnergyExample
import checkpoints.direct_capstone.DirectCH.EnergySecant
import checkpoints.direct_capstone.DirectCH.OrderedExample
import checkpoints.direct_capstone.DirectCH.EnergyPartitions
import checkpoints.direct_capstone.DirectCH.SpectralRefutations
import checkpoints.direct_capstone.DirectCH.PsiFunctional
import checkpoints.direct_capstone.DirectCH.OrientedClosure
import checkpoints.direct_capstone.DirectCH.CriticalBCCT
import checkpoints.direct_capstone.DirectCH.ThinningDual
import checkpoints.direct_capstone.DirectCH.BrownianThinning
import checkpoints.direct_capstone.DirectCH.MixedExample
import checkpoints.direct_capstone.DirectCH.Selector
import checkpoints.direct_capstone.DirectCH.SelectorDual
import checkpoints.direct_capstone.DirectCH.SelectorFibers
import checkpoints.direct_capstone.DirectCH.SelectorPacking
import checkpoints.direct_capstone.DirectCH.SelectorSix
import checkpoints.direct_capstone.DirectCH.SelectorBlocks
import checkpoints.direct_capstone.DirectCH.SelectorRadius
import checkpoints.direct_capstone.DirectCH.FracDomNonedge
import checkpoints.direct_capstone.DirectCH.SeymourMinimum
import checkpoints.direct_capstone.DirectCH.DomPriceKernel
import checkpoints.direct_capstone.DirectCH.DomPriceDan27
import checkpoints.direct_capstone.DirectCH.DomPriceStructure
import checkpoints.direct_capstone.DirectCH.StarPlusReduction
import checkpoints.direct_capstone.DirectCH.StarPlusGraph
import checkpoints.direct_capstone.DirectCH.SeymourPack
import checkpoints.direct_capstone.DirectCH.SkewFirst
import checkpoints.direct_capstone.DirectCH.SkewBarrier
import checkpoints.direct_capstone.DirectCH.SkewStep
import checkpoints.direct_capstone.DirectCH.SkewContrast
import checkpoints.direct_capstone.DirectCH.SkewLimit
import checkpoints.direct_capstone.DirectCH.SkewContact
import checkpoints.direct_capstone.DirectCH.SkewThree
import checkpoints.direct_capstone.DirectCH.RowChoice
import checkpoints.direct_capstone.DirectCH.RowSwitch
import checkpoints.direct_capstone.DirectCH.JointRows
import checkpoints.direct_capstone.DirectCH.RowChildren
import checkpoints.direct_capstone.DirectCH.RowTree
import checkpoints.direct_capstone.DirectCH.RowBalance
import checkpoints.direct_capstone.DirectCH.RowCollision
import checkpoints.direct_capstone.DirectCH.RowLower
import checkpoints.direct_capstone.DirectCH.RowWitness
import checkpoints.direct_capstone.DirectCH.RowThree
import checkpoints.direct_capstone.DirectCH.TangentGame
import checkpoints.direct_capstone.DirectCH.TangentSupport
import checkpoints.direct_capstone.DirectCH.TangentSimple
import checkpoints.direct_capstone.DirectCH.TangentCompletion
import checkpoints.direct_capstone.DirectCH.TangentPair
import checkpoints.direct_capstone.DirectCH.TangentRigid
import checkpoints.direct_capstone.DirectCH.TangentPrime
import checkpoints.direct_capstone.DirectCH.TangentCurvature
import checkpoints.direct_capstone.DirectCH.TangentDescent
import checkpoints.direct_capstone.DirectCH.TangentThree
import checkpoints.direct_capstone.DirectCH.TangentActions
import checkpoints.direct_capstone.DirectCH.TangentLinear
import checkpoints.direct_capstone.DirectCH.RestoreMix
import checkpoints.direct_capstone.DirectCH.RestorePrices
import checkpoints.direct_capstone.DirectCH.RestorePeel
import checkpoints.direct_capstone.DirectCH.RestoreThree
import checkpoints.direct_capstone.DirectCH.RectangleSupport
import checkpoints.direct_capstone.DirectCH.RectangleGame
import checkpoints.direct_capstone.DirectCH.RectangleCover
import checkpoints.direct_capstone.DirectCH.RectangleThrough
import checkpoints.direct_capstone.DirectCH.RectangleBalls
import checkpoints.direct_capstone.DirectCH.RectangleLiteral
import checkpoints.direct_capstone.DirectCH.RectangleDeletion
import checkpoints.direct_capstone.DirectCH.DeletionFrame
import checkpoints.direct_capstone.DirectCH.DeletionSigns
import checkpoints.direct_capstone.DirectCH.DeletionMinor
import checkpoints.direct_capstone.DirectCH.DeletionChoice
import checkpoints.direct_capstone.DirectCH.DeletionCards
import checkpoints.direct_capstone.DirectCH.DeletionCriterion
import checkpoints.direct_capstone.DirectCH.DeletionInduction
import checkpoints.direct_capstone.DirectCH.DeletionHull
import checkpoints.direct_capstone.DirectCH.DeletionReflection
import checkpoints.direct_capstone.DirectCH.ReflectionThree
import checkpoints.direct_capstone.DirectCH.UniformChildren
import checkpoints.direct_capstone.DirectCH.NonedgePayment
import checkpoints.direct_capstone.DirectCH.PaymentThree
import checkpoints.direct_capstone.DirectCH.AffinePayment
import checkpoints.direct_capstone.DirectCH.RowProduct
import checkpoints.direct_capstone.DirectCH.ProductTest
import checkpoints.direct_capstone.DirectCH.ProductCone
import checkpoints.direct_capstone.DirectCH.ProductPrime
import checkpoints.direct_capstone.DirectCH.ProductThree
import checkpoints.direct_capstone.DirectCH.RowSplit
import checkpoints.direct_capstone.DirectCH.SplitDepth
import checkpoints.direct_capstone.DirectCH.SplitThree
import checkpoints.direct_capstone.DirectCH.SplitDual
import checkpoints.direct_capstone.DirectCH.SplitShares
import checkpoints.direct_capstone.DirectCH.SplitRates
import checkpoints.direct_capstone.DirectCH.RateLift
import checkpoints.direct_capstone.DirectCH.RateScores
import checkpoints.direct_capstone.DirectCH.RateThree
import checkpoints.direct_capstone.DirectCH.RowTop
import checkpoints.direct_capstone.DirectCH.RowDiscount
import checkpoints.direct_capstone.DirectCH.RowCounter
import checkpoints.direct_capstone.DirectCH.RowCoins
import checkpoints.direct_capstone.DirectCH.RowSquares
import checkpoints.direct_capstone.DirectCH.RowRefutation
import checkpoints.direct_capstone.DirectCH.RowPeak
import checkpoints.direct_capstone.DirectCH.PeakSquares
import checkpoints.direct_capstone.DirectCH.ChargeMatrix
import checkpoints.direct_capstone.DirectCH.ChargeCut
import checkpoints.direct_capstone.DirectCH.ChargeDual
import checkpoints.direct_capstone.DirectCH.ChargeThree
import checkpoints.direct_capstone.DirectCH.CubicFrame
import checkpoints.direct_capstone.DirectCH.CubicPriceForms
import checkpoints.direct_capstone.DirectCH.CubicPriceChoice
import checkpoints.direct_capstone.DirectCH.CubicPrice
import checkpoints.direct_capstone.DirectCH.CubicArea
import checkpoints.direct_capstone.DirectCH.CubicTrapBase
import checkpoints.direct_capstone.DirectCH.CubicTrapRow
import checkpoints.direct_capstone.DirectCH.CubicTrap
import checkpoints.direct_capstone.DirectCH.CubicPivot
import checkpoints.direct_capstone.DirectCH.CubicDemand
import checkpoints.direct_capstone.DirectCH.CubicLevels
import checkpoints.direct_capstone.DirectCH.CubicDegree
import checkpoints.direct_capstone.DirectCH.CubicWeighted
import checkpoints.direct_capstone.DirectCH.CubicExclusion
import checkpoints.direct_capstone.DirectCH.ShortArcProduct
import checkpoints.direct_capstone.DirectCH.ShortArcBound
import checkpoints.direct_capstone.DirectCH.ShortArcThree
import checkpoints.direct_capstone.DirectCH.ShortArcOriented
import checkpoints.direct_capstone.DirectCH.PathReply
import checkpoints.direct_capstone.DirectCH.PathReserve
import checkpoints.direct_capstone.DirectCH.PathBank
import checkpoints.direct_capstone.DirectCH.PathContest
import checkpoints.direct_capstone.DirectCH.WheelLocal
import checkpoints.direct_capstone.DirectCH.WheelCosts
import checkpoints.direct_capstone.DirectCH.WheelBound
import checkpoints.direct_capstone.DirectCH.WheelThree
import checkpoints.direct_capstone.DirectCH.WheelCross
import checkpoints.direct_capstone.DirectCH.WheelMeet
import checkpoints.direct_capstone.DirectCH.WheelPair
import checkpoints.direct_capstone.DirectCH.WheelBall
import checkpoints.direct_capstone.DirectCH.WheelColor
import checkpoints.direct_capstone.DirectCH.WheelLoss
import checkpoints.direct_capstone.DirectCH.WheelCover
import checkpoints.direct_capstone.DirectCH.WheelRegion
import checkpoints.direct_capstone.DirectCH.WheelScale
import checkpoints.direct_capstone.DirectCH.WheelPack
import checkpoints.direct_capstone.DirectCH.RankStep
import checkpoints.direct_capstone.DirectCH.RankCuts
import checkpoints.direct_capstone.DirectCH.RankGirth
import checkpoints.direct_capstone.DirectCH.RankThree
import checkpoints.direct_capstone.DirectCH.DenseEnergy
import checkpoints.direct_capstone.DirectCH.DenseCut
import checkpoints.direct_capstone.DirectCH.DenseForce
import checkpoints.direct_capstone.DirectCH.DenseLimits
import checkpoints.direct_capstone.DirectCH.DenseThree
import checkpoints.direct_capstone.DirectCH.LayerStep
import checkpoints.direct_capstone.DirectCH.LayerBudget
import checkpoints.direct_capstone.DirectCH.LayerCut
import checkpoints.direct_capstone.DirectCH.LayerProfile
import checkpoints.direct_capstone.DirectCH.LayerStrong
import checkpoints.direct_capstone.DirectCH.LayerShell
import checkpoints.direct_capstone.DirectCH.LayerThree
import checkpoints.direct_capstone.DirectCH.ForkIdentity
import checkpoints.direct_capstone.DirectCH.ForkCount
import checkpoints.direct_capstone.DirectCH.ForkCharge
import checkpoints.direct_capstone.DirectCH.ForkFourth
import checkpoints.direct_capstone.DirectCH.ForkOrders
import checkpoints.direct_capstone.DirectCH.ForkLoss
import checkpoints.direct_capstone.DirectCH.ForkLiteral
import checkpoints.direct_capstone.DirectCH.QuarterPay
import checkpoints.direct_capstone.DirectCH.QuarterLow
import checkpoints.direct_capstone.DirectCH.QuarterSpace
import checkpoints.direct_capstone.DirectCH.QuarterLedger
import checkpoints.direct_capstone.DirectCH.QuarterCut
import checkpoints.direct_capstone.DirectCH.QuarterOverlap
import checkpoints.direct_capstone.DirectCH.QuarterThree
import checkpoints.direct_capstone.DirectCH.PoolCredit
import checkpoints.direct_capstone.DirectCH.PoolTotal
import checkpoints.direct_capstone.DirectCH.PoolSpread
import checkpoints.direct_capstone.DirectCH.PoolBalance
import checkpoints.direct_capstone.DirectCH.PoolSides
import checkpoints.direct_capstone.DirectCH.DuplexTransfer
import checkpoints.direct_capstone.DirectCH.DuplexPath
import checkpoints.direct_capstone.DirectCH.DuplexProduct
import checkpoints.direct_capstone.DirectCH.DuplexCut
import checkpoints.direct_capstone.DirectCH.DuplexSupply
import checkpoints.direct_capstone.DirectCH.DuplexInterior
import checkpoints.direct_capstone.DirectCH.DuplexBoundary
import checkpoints.direct_capstone.DirectCH.DuplexRaise
import checkpoints.direct_capstone.DirectCH.DuplexCap
import checkpoints.direct_capstone.DirectCH.DuplexCollision
import checkpoints.direct_capstone.DirectCH.DuplexDegree
import checkpoints.direct_capstone.DirectCH.CutStraddle
import checkpoints.direct_capstone.DirectCH.SkewPencil
import checkpoints.direct_capstone.DirectCH.TangentStructure
import checkpoints.direct_capstone.DirectCH.TangentInterior
import checkpoints.direct_capstone.DirectCH.QuadHinge
import checkpoints.direct_capstone.DirectCH.BiSeymour3Free
import checkpoints.direct_capstone.DirectCH.NoOtoISeymour
import checkpoints.direct_capstone.DirectCH.AllQFoldSeymour
import checkpoints.direct_capstone.DirectCH.MultiResidualBCCT
import checkpoints.direct_capstone.DirectCH.DiagonalRows
import checkpoints.direct_capstone.DirectCH.DiagonalRaw
import checkpoints.direct_capstone.DirectCH.DiagonalOptimum
import checkpoints.direct_capstone.DirectCH.DiagonalMask
import checkpoints.direct_capstone.DirectCH.DiagonalCharge
import checkpoints.direct_capstone.DirectCH.DiagonalThree
import checkpoints.direct_capstone.DirectCH.DiagonalCore
import checkpoints.direct_capstone.DirectCH.DiagonalPrices
import checkpoints.direct_capstone.DirectCH.DiagonalInduction
import checkpoints.direct_capstone.DirectCH.DiagonalCover
import checkpoints.direct_capstone.DirectCH.DiagonalLiteral
import checkpoints.direct_capstone.DirectCH.DiagonalProduct
import checkpoints.direct_capstone.DirectCH.DiagonalSigned
import checkpoints.direct_capstone.DirectCH.EchoMass
import checkpoints.direct_capstone.DirectCH.EchoTest
import checkpoints.direct_capstone.DirectCH.EchoMixed
import checkpoints.direct_capstone.DirectCH.EchoBalance
import checkpoints.direct_capstone.DirectCH.EchoFirst
import checkpoints.direct_capstone.DirectCH.EchoLiteral
import checkpoints.direct_capstone.DirectCH.PriceCore
import checkpoints.direct_capstone.DirectCH.CH3Capstone
import checkpoints.direct_capstone.DirectCH.SquareComparison
import checkpoints.direct_capstone.DirectCH.SquareBlocks
import checkpoints.direct_capstone.DirectCH.SquareMargins
import checkpoints.direct_capstone.DirectCH.SquareExit
import checkpoints.direct_capstone.DirectCH.PotentialFlow
import checkpoints.direct_capstone.DirectCH.PotentialTen
import checkpoints.direct_capstone.DirectCH.RazborovIncidence
import checkpoints.direct_capstone.DirectCH.OpenLinks
import checkpoints.direct_capstone.DirectCH.FiberJoin
import checkpoints.direct_capstone.DirectCH.LinkMix
import checkpoints.direct_capstone.DirectCH.OpenThirteen
import checkpoints.direct_capstone.DirectCH.ArcHull
import checkpoints.direct_capstone.DirectCH.ArcSupport
import checkpoints.direct_capstone.DirectCH.FrameExit
import checkpoints.direct_capstone.DirectCH.MixDual
import checkpoints.direct_capstone.DirectCH.OpenTwentyEight
import checkpoints.direct_capstone.DirectCH.LinkSub
import checkpoints.direct_capstone.DirectCH.LinkBill
import checkpoints.direct_capstone.DirectCH.LinkClosure
import checkpoints.direct_capstone.DirectCH.LinkPath
import checkpoints.direct_capstone.DirectCH.ArcProjection
import checkpoints.direct_capstone.DirectCH.RowSupport
import checkpoints.direct_capstone.DirectCH.ArcAlternative
import checkpoints.direct_capstone.DirectCH.ArcSlack
import checkpoints.direct_capstone.DirectCH.ArcPivot
import checkpoints.direct_capstone.DirectCH.WalkSlack
import checkpoints.direct_capstone.DirectCH.BlockTransit
import checkpoints.direct_capstone.DirectCH.TransitPaths
import checkpoints.direct_capstone.DirectCH.TransitCycle
import checkpoints.direct_capstone.DirectCH.TransitMatching
import checkpoints.direct_capstone.DirectCH.TransitSub
import checkpoints.direct_capstone.DirectCH.TransitTen
import checkpoints.direct_capstone.DirectCH.TransitFour
import checkpoints.direct_capstone.DirectCH.TransitExit
import checkpoints.direct_capstone.DirectCH.StrictOrder
import checkpoints.direct_capstone.DirectCH.MaskedSquare
import checkpoints.direct_capstone.DirectCH.MaskedPrice
import checkpoints.direct_capstone.DirectCH.MaskedBands
import checkpoints.direct_capstone.DirectCH.MaskedExit
import checkpoints.direct_capstone.DirectCH.DeletionExit
import checkpoints.direct_capstone.DirectCH.TailLiteral
import checkpoints.direct_capstone.DirectCH.RowOrders
import checkpoints.direct_capstone.DirectCH.HeadExit
import checkpoints.direct_capstone.DirectCH.RankedReturns
import checkpoints.direct_capstone.DirectCH.DonorExit
import checkpoints.direct_capstone.DirectCH.WindowExit
import checkpoints.direct_capstone.DirectCH.TurnPairs
import checkpoints.direct_capstone.DirectCH.GroupTurns
import checkpoints.direct_capstone.DirectCH.ReleaseRanks
import checkpoints.direct_capstone.DirectCH.FocusLiteral
import checkpoints.direct_capstone.DirectCH.RimLiteral
import checkpoints.direct_capstone.DirectCH.RimSquare
import checkpoints.direct_capstone.DirectCH.GapTarget
import checkpoints.direct_capstone.DirectCH.GapMatching
import checkpoints.direct_capstone.DirectCH.GapRepair
import checkpoints.direct_capstone.DirectCH.GapDrift
import checkpoints.direct_capstone.DirectCH.GapHead
import checkpoints.direct_capstone.DirectCH.GapMoment
import checkpoints.direct_capstone.DirectCH.HingeCover
import checkpoints.direct_capstone.DirectCH.HingeTilt
import checkpoints.direct_capstone.DirectCH.ArcChoice
import checkpoints.direct_capstone.DirectCH.PeriodFin
import checkpoints.direct_capstone.DirectCH.LevelRepair
import checkpoints.direct_capstone.DirectCH.FluxScore
import checkpoints.direct_capstone.DirectCH.PaymentPeriod
import checkpoints.direct_capstone.DirectCH.PaymentFirst
import checkpoints.direct_capstone.DirectCH.ShiftContact
import checkpoints.direct_capstone.DirectCH.VertexExchange
import checkpoints.direct_capstone.DirectCH.VertexPivot
import checkpoints.direct_capstone.DirectCH.VertexLocal
import checkpoints.direct_capstone.DirectCH.DegreeThird
import checkpoints.direct_capstone.DirectCH.DegreeThirdExit
import checkpoints.direct_capstone.DirectCH.DegreeReserve
import checkpoints.direct_capstone.DirectCH.ThirdClash
import checkpoints.direct_capstone.DirectCH.ThirdCenter
import checkpoints.direct_capstone.DirectCH.ThirdPressure
import checkpoints.direct_capstone.DirectCH.ThirdBounds
import checkpoints.direct_capstone.DirectCH.LoadSquares
import checkpoints.direct_capstone.DirectCH.LoadGroups
import checkpoints.direct_capstone.DirectCH.LoadTargets
import checkpoints.direct_capstone.DirectCH.LoadDescent
import checkpoints.direct_capstone.DirectCH.LoadCycles
import checkpoints.direct_capstone.DirectCH.LoadCut
import checkpoints.direct_capstone.DirectCH.LoadPrices
import checkpoints.direct_capstone.DirectCH.GramLoads
import checkpoints.direct_capstone.DirectCH.GramTargets
import checkpoints.direct_capstone.DirectCH.GramPressure
import checkpoints.direct_capstone.DirectCH.GramKernel
import checkpoints.direct_capstone.DirectCH.GramClash
import checkpoints.direct_capstone.DirectCH.GapColumnBound
import checkpoints.direct_capstone.DirectCH.GapRecursion
import checkpoints.direct_capstone.DirectCH.GapFractionalPlay

/-! # Direct Minimal Capstone for Literal `CH.CaccettaHaggkvistConjecture`

Top-level hub and standard-axiom audit for the Direct CH Capstone.
The theorems live in `namespace LeanCH.DirectCapstone` under `checkpoints/direct_capstone/DirectCH/`.

1. `DirectCH.Primitives` (§1–§2.1): Digraph primitives, literal `CH.Digraph` bridge,
   `mSubMatForm`, real-matrix lemmas, modular substitution & finite-sum utilities.
2. `DirectCH.Obstructions` (§2): `DirectCHObstruction`, `(T_q)`, distances/modules,
   paired bounds, unconditional `α(D) ≤ 2`, and `LeastLiteralCHCounterexample`.
3. `DirectCH.PruningBlowup` (§3): Asymmetric matrix pruning, transitive blowup reduction
   (`BallReduction`, `StrictBallSubsetGrowth`), and two-step exterior collapse.
4. `DirectCH.StructuredClasses` (§4): No-transitive-triangle closures (`BCW(4)`, Conj. E,
   Sullivan-2, `CH(3)`), prime Abelian Cayley Hall matching, and `SeymourDeletion`.
   `DirectCH.SeymourSupport`, `DirectCH.SeymourExpansion` and `DirectCH.SeymourReach`
   extend the deletion argument to low-indegree sets, a total deficit bound,
   walk projections and induction on common successors.
5. `DirectCH.CH3SmallR` (§4.3): Unconditional literal `CH(3)` for all `1 ≤ r ≤ 8` (`n ≤ 24`).
6. `DirectCH.PhiFunctional` (§5.1–§5.4): Shifted quadratic functional `Φ_q`, modular
   substitution, complete `Φ₂ ≥ 0`, extremal rigidity, `mSubMatForm` unification, and `Φ_q^+`.
7. `DirectCH.PhiVectorSPN` (§5.5): Vector-valued `Φ_q`, `SPN` duality, doubly-stochastic
   `PA`, tight/interval circulants, Contraction-`U`, lift `C_q`, and `OneNegSPN`.
   `NonedgeSPN` separates nonedge-only corrections and proves a
   unit-capped repair of minimum arc support on a prime ten-vertex graph.
   `UnitCap` proves that one correction per orthant suffices for all
   signed rank-one tests in the fractional box exactly when the scalar
   tests pass, and reduces these tests to positive binary ones on initial segments.
   `SliceNonedgeSPN` refutes simultaneous unit-capped SPN even at `q = 2` (`n = 8`,
   rank-2 integer witness on a strongly connected 27-arc oriented graph) and develops
   the `t = W` slice non-edge-only SPN program (`M_{Φ_q} ∈ PSD + NE_{≥0}`): exact
   all-`q` rank-1-negative parametric identity, unconditional `1⊥` closure with gap
   `q²/4 - 1`, signed reverse-equalizer and in-regular closures, unconditional `q = 2`,
   pure-PSD transitive tournaments for all `q ≥ 2`, and direct bridge to literal `CH`.
8. `DirectCH.CriticalCore` (§5.6 Core): `PurePSDCriticalCore`/`Obstruction`, `GoldenDual`,
   `UniformDeletion`, fractional vertex-merge, and centered-`B` strict asymmetry.
   `DirectCH.PairedCuts` gives the equivalent weighted degree test on every
   initial segment, the strict cut theorem and exact linear alternatives.
   `DirectCH.ArcCoupling` gives endpoint minimax, completion, distance tests
   and a sufficient packing condition for an arc distribution.
   `DirectCH.CycleExterior` counts the exterior of a branching shortest cycle
   and proves fractional copositivity through order 2q by spacing branches.
   `DirectCH.BoundaryCertificate` and `DirectCH.BoundaryChains` close order
   2q + 1 by counting degree excess. `DirectCH.SharpTwo` gives the sharp
   degree-two consequences. `DirectCH.SuccessorCover` lifts the weighted
   result to graphs covered by small families of successor sets.
   `DirectCH.CycleContacts` and `DirectCH.CyclePartition` bound arcs between
   shortest cycles and give literal CH for partitions with local switches.
   `DirectCH.ExteriorBeyond` and `DirectCH.DisjointClosure` force singleton
   degrees and intersecting shortest cycles at order 2q + 2. The proof
   uses `TwoCycleCosts`, `CycleEquality`, `CrossRigidity`, `CyclePair`,
   `PairPrices` and `SmallContacts` for counts and integer certificates.
   `DirectCH.DoubleBoundary` closes the full range through 2q + 2.
   `PositiveChains` handles positive chain lengths. `CubicFork`,
   `ForkShape`, `ForkUnique`, `ForkSaving`, `ForkThree` and `ChainCharge`
   handle length zero and sum the resulting degree bounds.
   `DirectCH.ExteriorOrder` bounds endpoint degrees at larger orders
   and handles minimum degree three at order 2q + 3. `BlockCovers`
   extends the weighted bound to real rank and cycle packings.
   `UnitLoads`, `Bypass`, `LoadGeometry`, `PairBypass` and `ExactSupport`
   give an exact inverse-matrix test for literal CH. The least support
   branches in both directions and pairs of large combined weight must
   occur on a common shortest cycle.
   `PriorCutoff`, `LoadRigidity`, `VisitBound` and `CycleConcentration`
   force simple cycles through prescribed sets by lowering the cutoff.
   `InverseCuts` and `LoadExterior` use minimal order for signed
   changes of weights and exchanges along a shortest cycle.
   `ConeSigns`, `InverseSign` and `CycleCoverParity` prove a strict
   excess of odd cycle covers at every least failure.
   `ShiftInverse` proves positivity off the diagonal for the inverse of
   I + qA − J at a least shifted failure. `OppositeBanks` and
   `BankDistribution` use two-step walks at cutoff three to capture a
   uniform fraction of all its columns with one distribution on nonedges.
   `ShiftMinimal` tests arc deletion on that inverse. `SquareMass`,
   `SquareFamily` and `SquareReturns` force many directed squares and
   many rotations inside a common family of opposite pairs.
   `SeymourClones` chooses one expanding probability for all subsets
   of incoming neighborhoods. `CommonCuts` uses it for weak shifted
   loads on both orientations at once.
   `TiedNeighborhoods` through `TiedClosure` prove the near-regular
   bound at all orders if the tied vertices have acyclic incoming
   neighborhoods or tournament outgoing neighborhoods.
   `TiedGaps` through `TiedNested` allow repeated substitution into
   intervals on the tied set. The local conditions are needed only at
   the leaves. The projection reaches all vertices at each split.
   `TiedPrime` and `TiedQuotient` then reduce the general near-regular
   case to classifying prime equality supports for the subset law.
   The simultaneous cuts in `SeymourCuts` and `ContactPrimitive`
   reduce a least exception to two strictly positive laws. The
   lifting proof excludes every zero of the reverse law by descent
   through its positive support.
   Simultaneous deletion then forces the two laws to coincide,
   with equal outgoing, incoming and missing mass at every vertex
   (`ContactBalance`). A cycle of local sink choices suffices for
   the interval classification (`ContactSinks`).
   The argument for arbitrary sets (`SeymourSetCuts`) and the
   common-parent module (`ContactModule`) finish the classification.
   `literal_CH3_near_regular` in `ContactClosure` proves the ceiling
   bound for n ≤ 3r with minimum indegree ≥ r - 1.
   The independent price test in `ContactWeighted` gives the full
   shifted bound at three whenever a positive weighting makes each
   outgoing mass at least the corresponding nonneighbor mass.
   At order 3r + 1, `ContactRegular` classifies the equality cases
   under the price hypothesis and forces all positive weak prices
   to be constant. `ContactSaddle` proves that both shifted tests
   have the same unique optimal distribution.
   The induction in `ContactLocate` permits zero prices. By
   `ContactZeros`, even a nonzero weak law on a proper support
   rules out a first shifted failure at cutoff three.
   The two path selections in `PathWeighted` charge the same row
   deficits. `PathReverse` gives a factor of two upon reversing
   the graph. `PathLiteral` forces a total shortfall on partial
   cuts, and `PathFirst` reduces cutoff three to covering the
   row deficits in either orientation of a first failure.
   `PathReply` through `PathContest` retain charge exclusions and
   disjoint opposite targets for real weights. An extra allowance
   on an ordered gap is shared across both surviving families.
   `WheelLocal` through `WheelThree` give the literal cycle bound
   when short directed cycles in all outgoing neighborhoods can
   be hit by a small common set, without an indegree hypothesis.
   `WheelPair` further shows that pairwise intersection of all
   outgoing neighborhood cycles suffices for the same conclusion.
   `WheelPack` forces a growing number of vertex-disjoint cycles
   of this kind by coloring and pricing deficient sets at three scales.
   `RankStep` through `RankThree` bound the arcs into one side of
   a partition using an order of that side. Every set hitting all
   short cycles must itself contain many arcs.
   `DenseEnergy` through `DenseThree` use weighted Seymour on the
   other side. Every feedback vertex set must also span nonedges.
   Dense sets force high internal degrees in the successors outside.
   `LayerStep` through `LayerThree` count targets at complementary
   thresholds. They constrain every subset of a feedback vertex set
   and force cycles in the first two outgoing layers of sparse groups.
   `ForkIdentity` through `ForkLiteral` count independent triples and
   pairs of nonadjacent parents. They prove the literal bound for
   constant outdegree and independence number at most three, and
   quantify how many triples must extend in the remaining cases.
   `QuarterPay` through `QuarterThree` split the cost across all
   three pairs. In a regular failure many independent triples must
   have at least two extensions, even with cyclic common nonneighborhoods.
   `PoolCredit` through `PoolSides` cancel the two ends of every arc
   among common nonneighbors. This gives the literal bound at constant
   outdegree when the counts of vertices adjacent to just one member
   of an independent triple satisfy the three side inequalities.
   `PathTags` allows different prices at the ends and in the middle
   of a path. `PathCubic` uses induction inside each row to give
   an unconditional weighted bound. `PathDegree` proves the exact
   cubic test and the rational threshold `0.342702 · (n - 1)`.
   `CubicFrame` through `CubicExclusion` rule out approaching the
   cubic root. They prove a uniform positive improvement in the
   degree coefficient and the corresponding literal cycle theorem.
   `DuplexTransfer` through `DuplexDegree` prove the explicit bound
   `0.342699 · (n - 1)` by counting uncovered nonedges in both
   orders and bounding the mass of the resulting selected arcs.
   `DuplexRaise` and `DuplexCap` use a price increase on the
   well-covered exterior to limit every selected row individually.
   `ArcLayers` charges a separate price per arc. `FocusPressure`
   through `FocusLiteral` use one target and the 52 percent
   lower-tail bound to control every pair of disjoint sets with
   no arcs from the first to the second. At n ≤ 3r, one indegree
   h with 400(h + 1) + 1267r ≥ 600n gives the literal conclusion.
   `LocalRebates` and `RimCost` bound the total fractional discount
   required by all cuts. `RimPrices` through `RimLiteral` combine
   disjoint cycle counts with discounts at successive sizes.
   At n ≤ 3r a counterexample has k disjoint rims whenever
   k > 0, b ≥ 16, nk < 2^b and (240(kb)²)² ≤ n.
   `RimDebt` through `RimSquare` average covers on parent rows and
   charge each size range to a maximum weight disjoint family.
   For positive k,b with nk < 2^b the packing conclusion also holds
   whenever ((30 + 488b)kb)² ≤ n.
   `GapClip` through `GapTarget` bound signed reserves by row
   shortfalls. They prove the literal result at n ≤ 3r when every
   nonempty subset of an outgoing neighborhood has a vertex of
   internal outdegree at most three. They also give a test for
   unequal local bounds and a linear comparison on a first failure.
   `GapExtra` and `GapMatching` charge the shortfall on the smaller
   side. `GapHinge` through `GapMoment` bound each parent's share of
   the reverse shortfall. One unmatched vertex per row suffices for
   CH at n ≤ 3r with no indegree restriction. A more general test
   uses the first two moments of the unmatched counts.
   `GapRoute` and `GapRepair` allow an arbitrary second routing and
   charge only the negative opposite products. The remaining price
   and routing constraints are linear once the first rates are fixed.
   `GapThreshold` through `GapDrift` compute the exact routing cost
   by two families of cuts and give a deterministic assignment of
   head mass with credit proportional to weighted degree variance.
   The universal cut budget on a first failure remains open.
   `GapAdapt` through `GapHead` exchange quantifiers by finite
   minimax. One fixed mass repair exists exactly when one can pick
   a single head after seeing the interval charges. For an equalizer
   this compares the incoming charge to twice the degree imbalance.
   `HingePair` through `HingeCover` characterize failure of QuadHinge 3
   by linear inequalities with equality on occupied coordinates.
   Signed certificates may depend on which coordinates are occupied.
   `HingeReverse` proves invariance under arc reversal on each graph.
   `HingeTilt` reduces the supply to prime, strong, completed graphs.
   A certificate in either direction suffices. Alternatively both
   directions can use the relaxed bounds from the mass comparison.
   `ArcSavings` through `ArcChoice` remove the normalization on the
   head prices in `Q3ArcHeadClosure`. The minimum over incoming rates
   and zero is computed independently at each vertex. It suffices
   to beat the total mass on one orientation of a prime first failure.
   `peak_compare` improves every price choice by retaining credits
   below zero. `peak_floor` uses a single Hall transfer per row.
   `literal_CH3_of_signed_peaks` leaves a comparison without prices.
   `PeriodFour` through `PeriodFin` refute the universal stationary
   Target C at order `3*r+4`. These strong regular examples exclude
   every choice of stationary law. The literal cutoff is unaffected.
   `StationaryLevel` through `LevelRepair` let the graph choose one
   upper level of the same law. The proof covers the four-periodic
   obstruction for all orders in the family. Existence of a paying
   level in a first failure is open.
   `FluxPeel` through `FluxScore` restrict the level to the
   predecessors of a single vertex. Weighted Seymour gives a
   one-fifth stationary cut bound and two sufficient comparisons
   against the second-neighborhood deficit. Finding a paying
   predecessor set in every first failure remains open.
   `SharedPayment` through `PaymentPeriod` prove the exact minimum
   over bounded prices, its minimax converse and a composition
   theorem for arbitrary complete joins over an oriented graph.
   Equal mass per slot gives zero in every column on the full
   period-four family where every stationary law fails Target C.
   `PaymentWindow` and `PaymentFirst` descend to a prime, strongly
   connected first failure with one common bounded price and the
   degree window preserved. Ruling out this failure remains open.
   `PaymentContact` makes one law pay every signed two-step price
   in the presence of a positive weak law. `ShiftContact` uses
   proper-subset minimality to exclude even nonzero nonnegative
   weak laws on a ShiftCore. This rules out the entire regime of
   weighted indegree at least weighted outdegree minus one.
   `GapPotential` through `GapRecursion` let the retained vertices
   depend on the row prices. Each retained vertex may omit up to
   47 successors. Larger omissions can be handled recursively.
   `GapFractionalPlay` allows real discounts chosen after the prices,
   with one fixed local budget strictly below 48.
   On a first failure the all-nonneighbor Poisson equation converts
   the same price comparison into an allocation between predecessors
   and nonneighbors. The universal allocation remains open.
   `DiagonalRows` through `DiagonalCore` allow the last residual to
   lose its root and bound the cost of restoring prescribed directions.
   `DiagonalPrices` through `DiagonalLiteral` prove literal CH at three
   when a set of size at most the order divided by the square root of
   eight meets both diagonals of each directed square.
   `DiagonalProduct` and `DiagonalSigned` restrict the second price
   budget to those diagonals and retain signed residuals at cutoff three.
   `EchoMass` through `EchoLiteral` conserve the reciprocal prices and
   allow two independent assignments on opposite paths. They give a
   signed score test on the input and a separate test on a least failure.
   `SquareComparison` through `SquareExit` compare Seymour and CH scores
   on any number of blocks using the square roots of the dual weights.
   `PotentialTen` separates the four-state arc dual from stationary
   measures on a maximal 3-free graph.
   `RazborovIncidence` refutes the universal negative-cycle premise
   using the exact cycle sum from `CH3Capstone`.
   `FiberJoin` and `LinkMix` preserve all edge tests when joining
   consecutive distributions. `OpenThirteen` separates the four-state
   arc inequalities from the four-link version on a maximal graph.
   `FrameExit` restricts both tests to graphs on which nonnegative
   combinations of the arc rows can produce every unit vector.
   `MixDual` proves the converse for walk mixtures. `OpenTwentyEight`
   gives a strict separation from stationary solutions. `LinkClosure`
   lifts the arc inequalities with a correction at the endpoints.
   `ArcPivot` reduces the unrestricted case to finding a cheaper arc
   against an independent subsystem of at most n tight arcs.
   `WalkSlack` gives sparse certificates for both outcomes at each
   positive walk length, counting the strictly paid columns as well.
   `TransitPaths` allows a step inside a block with different entry
   and exit vertices. `TransitCycle` recovers four links on substitutions
   of the thirteen-vertex obstruction with a closed cycle in block eight.
   `TransitSub` identifies the two local degree errors under substitution.
   `TransitTen` uses the ten-vertex stationary obstruction itself in
   block eight to obtain a four-step solution.
   `TransitExit` proves that the internal inequality on four copies
   around a directed square is equivalent to the sharp positive-weight
   degree bound on the original graph.
   `MaskedExit` removes one matching per join. The resulting arc
   test needs only regular graphs with two ranges of overlaps and
   a weak degree bound throughout both types of neighborhoods.
   `DeletionExit` gives two equivalent forms of literal CH at cutoff
   three by induction on the number of deleted vertices. The rule
   for a single deletion holds within an explicit outdegree range.
   `TailLiteral` bounds the lowest 52 percent of the outgoing mass
   and uses the full degree list to detect short cycles. `RowOrders`
   uses integer bounds inside successor sets and proves literal CH
   at cutoff three through order 47, through 83 for orders congruent
   to two modulo three and through 121 for orders congruent to one.
   `DiscountExit` gives a cycle test using two vertex discounts and
   separate reserves on ordered nonedges. `LocalDiscount` proves
   that the coverage prices give the largest simultaneous reserves
   once the discounts have been chosen. `HeadPrices` computes
   discounts strictly below one third on a first shifted failure.
   `HeadExit` tests their total cost on a regular spanning subgraph.
   `RankedCorners` through `RankedExit` give independent replies
   to priority choices on short closed walks for every cutoff.
   `RankedPivot` uses one vertex at three. `RankedLaw` proves the
   equivalence between one fixed ordering working for every weight
   and a linear certificate with separate budgets at incoming arcs.
   `RankedSullivan` obtains a weighted Sullivan inequality using
   the intersection of both exact second neighborhoods, and sharp
   weighted CH at the same vertex. It reduces the universal target
   to certificates on prime graphs with two positive equalizers.
   `RankedReturns` eliminates the order when the choice may
   depend on the weights. It suffices to cover vertices using
   one reply to each arc entering a single pivot.
   `DonorPrices` and `DonorCover` convert adaptive responses on the
   successors of one deletion into a single signed transfer plan.
   `SourceCycle` and `SoleEscape` prove that one can choose a lightest
   vertex while preserving a missed successor for every surviving arc.
   `LightChild` replaces the restored column by total slack for exactly
   those weights minimized at that vertex. `DonorExit` reduces CH(3)
   to finding a transfer plan or passing this total slack test on
   every such deletion in one orientation. The general test is open.
   `CyclicWidth` proves sharp weighted CH(3) whenever every arc of
   a 3-free graph advances at most (n + 1)/3 places in a cyclic order.
   `ArcTurns` counts crossings along farthest choices. At n = 3r + 2
   `WindowBits` through `WindowOrder` give a common price by signed
   coefficients on overlapping triples. `WindowFamily` lifts through
   substitutions and allows one selected row per block. `WindowExit`
   combines smaller quotients and the circular case with the open
   deletion test. The circular order hypothesis is substantive.
   `TurnPairs` gives a second certificate supported on three ordered
   pairs with partial matchings to the next pair. The six rows may
   share external targets within each pair. This proves the weighted
   bound without assumptions on the other outgoing rows.
   `GroupExits` pays for repeated comparison classes by using only
   the unused nonneighbors outside the source class. `GroupTurns`
   proves the literal bound for oriented class layouts with a terminal
   class at each vertex and small internal rows. The classes may
   contain cycles, and the class graph may have directed triangles.
   `PriceRelease` minimizes the cost over simultaneous departures
   from a fixed price assignment. `ReleaseRanks` replaces the
   individual caps by a mean and a bound on the cheaper mass.
   The general charge bound on a first failure remains open.
   `ShortArcProduct` through `ShortArcOriented` transfer the coefficient
   to the number of outgoing arcs on digons or triangles in arbitrary
   loopless digraphs. The sharp incidence inequality is equivalent
   to the literal conjecture at cutoff three.
   `SquarePrice` proves reciprocal inequalities for opposite pairs.
   `SquarePlan` adds the costs on disjoint distance layers for every
   cutoff. `SquareClose` gives the literal conclusion under a quadratic
   error bound and a separate test on the shifted inverse vectors.
   `TransportAffinity` uses separate allocations on opposite arcs.
   `TransportWalk` proves the literal bound for nearly uniform weighted
   return counts. `TransportSum` allows either the original prices or
   their sum at each least failure.
   `TransportOptimum` computes both optimal scores by successive cuts.
   `TransportMix` proves failure for an interval of mixtures on eleven
   vertices. `TransportMove` tests a reversal using three inverse columns.
   `TransportVariance` uses the difference between incoming and outgoing
   loads to pay for unequal transport requests at opposite endpoints.
   `TransportPrime` excludes uniform joins by transferring mass within
   a proper subset and retains the contact gap at cutoff three.
   `TransportFloor` prices the unused first-band requests using
   minimality. `TransportFlow` combines this with a linear flow test.
   `TransportQuote` and `TransportPressure` reprice one endpoint
   at a time. `TransportIteration` and `TransportOrbit` prove that
   at a completed first failure the resulting positive budgets have
   nondecreasing ratios and decay at least geometrically.
   `TransportLimit` identifies the limiting ratio of simultaneous
   updates. `TransportMaximin` gives an attaining endpoint distribution
   and `TransportRepeat` lifts certificates through identical blocks.
   `CrossCut` prunes different families of roots with independent prices.
   `CrossPayment` uses the resulting column cuts to pay the backward
   deficits across all separations. Finding the cuts remains open.
   `CrossOverlap` cancels the two full budgets and proves the small
   row bound when complementary maximum cuts can be chosen disjoint.
   `CrossCover` proves the fractional cover dual to variable column
   prices. `CrossCollision` combines that cover with the first-band
   bound to exclude dominant backward deficits at cutoff three.
   `CrossExterior` makes the expansion strict on nonsingleton sets.
   `CrossSuffix` identifies the exact maximizing cut at every threshold.
   `CrossThree` supplies simultaneous links and a common pivot for the
   two price tests. `CrossRefutation` disproves the unrestricted price
   test on a 20-vertex circulant. The first-failure test stays open.
   `PoolContraction` contracts several blocks with shared successors.
   `PoolHall` bounds complete rectangles on every inverse column.
   `PoolDual` finds one distribution on the merged rows for all columns.
   `PoolDeletion` quantifies the reserve by deleting the targets in reverse.
   `PoolThree` combines the strict rectangle bound with terminal prices
   and reduces the three-cycle bound to finding a repair.
   `SkewFirst` through `SkewThree` interpolate from the shifted matrix
   to weighted Seymour. A failure forces a singular parameter with
   distinct nonnegative left and right null vectors and a prescribed
   sign on the difference of the two directed arc sums. Exclusion of
   these crossings, or a bounded energy ratio there, remains open.
   `RowChoice` through `RowThree` force another test strictly below
   the Seymour endpoint. At interior parameters the two null supports
   must fail simultaneous linear inequalities in opposite orientations.
   `JointRows` identifies the exact same-vertex assertion equivalent to
   having a simultaneous certificate on every principal restriction.
   `TangentGame` through `TangentThree` pass to a prime graph with
   positive null vectors spanning both kernels. The remaining inverse
   symmetry test has a single real parameter strictly below one.
   `TangentActions` and `TangentLinear` eliminate that parameter
   from a sufficient test using two signed matrix multipliers.
   The second matrix image may have entries of both signs.
   `RestoreMix` through `RestoreThree` balance deletion prices
   by transfers of slack. Pruning finds the largest set of deletions
   satisfying the two aggregate endpoint bounds.
   `RectangleSupport` through `RectangleDeletion` prove literal CH
   equivalent to simultaneous prices on all directed rectangles
   and to the weighted positive ball law on completed graphs.
   Smaller orders supply the rectangle prices in both directions.
   `DeletionFrame` through `DeletionInduction` prove that any choice
   of rectangle prices on the deletions suffices whenever a parent
   price exists. A nonpositive principal minor of the matrix of
   shifted errors is necessary and sufficient for such a mixture.
   `DeletionHull` through `PaymentThree` transfer from signed child
   prices to every vector with nonnegative image. Paying for each
   deletion against the diagonal and nonedges in either orientation
   is equivalent through each order to excluding every strictly
   positive game on the uniform interpolation interval.
   `AffinePayment` gives a sufficient test with only three linear
   inequalities per quadratic in the parameter.
   `RowProduct` through `ProductThree` isolate a negative product
   of the two row slacks on a prime strongly connected graph. All
   other products vanish. A weighted quadratic certificate on the
   cone of Seymour slacks suffices to exclude this obstruction.
   `RowSplit` through `SplitDual` replace separate row alternatives
   by linear decompositions of the same vector. Testing blocks of
   any size suffices. The full block is exact for the simultaneous
   row problem, and singleton blocks admit linear score certificates.
   `SplitShares` through `RateThree` couple the branch weights across
   all nonnegative demands. Coordinate demands suffice for a common
   solution. Incompatible linear bounds on the same weights rule it out.
   `RowTop` proves that each feasible pair of cap vectors has a greatest
   response on a first failure. At least one cap per vertex is tight.
   `RowDiscount` uses this to exclude all choices with one linear system.
   `RowCounter` through `RowRefutation` disprove universal feasibility
   of that system at order 62. The single semidefinite test of
   `RowSquares` excludes the obstruction and every 3-free graph
   satisfying the reverse norm comparison.
   `RowPeak` lowers the Seymour cap to zero and raises it at just
   one vertex with a negative shifted score. `PeakSquares` rules out
   the resulting prices by a quadratic certificate on the shifted cap.
   `ChargeMatrix` through `ChargeThree` prove exact duality between
   a nonedge transport with variable diagonal weights and a vertex
   inequality with signed offsets. The qualitative version of the
   inequality also suffices for the literal bound at three.
   `RankMidpoint` bounds the two deviations of the missing counts
   between cyclic lists in every graph without a return at the given
   length. `RankLiteral` gives the ceiling bound from upper bounds
   on exits outside the next list, including the ordered block test.
   `GapLiteral` proves a minimum count of nonedges linked by two
   steps and gives weighted and integer cycle tests from this count.
   `GapDensity` combines the two path estimates at a minimum to
   bound all ordered nonedges below by 2.384699 times the square
   of the minimum outdegree and prove a literal arc count test.
   `AdaptiveDensity` raises the bound to five quarters of the squared
   minimum outdegree in unordered pairs linked by two steps. It
   gives a weighted test and two literal counting tests.
   `RadiusGirth` proves a cycle bound of the ceiling of n/r plus ten
   at every positive minimum outdegree. It uses a two-level extension
   of the reciprocal outdegree bound and controls all forward balls
   through half the cutoff.
   `ArcBalls` counts joint successor sets at every cutoff. `ArcBoundary`
   proves the triangle bound when their induced minimum outdegrees
   average at most one, without any lower bound on indegrees.
   `SignedSlice` and `AlignedScalar` identify the fractional condition
   with signed binary tests at shifts lW satisfying l² + 1 ≤ ql.
   `AlignedVector` and `AlignedClosure` handle vector prices at the
   endpoints and on graphs with a sink or a universal source, and
   compare positive tests and PSD on a first fractional obstruction.
   `CorrectedScalar` reduces the same fractional question to strongly
   connected graphs. `PairEnergy` and `EnergySubstitution` give a sufficient
   two-price bound preserved by substitution and deletion of arcs.
   `VectorPacking` proves the vector nonedge estimate on interval circulants
   at or above the sharp order.
   `TriangleFreeEnergy` handles all orientations of triangle-free graphs
   at three. `EnergyVectors` gives the nonedge-only slice after modular
   substitutions. `EnergyDirection` and `EnergyDescent` reduce the scalar
   problem to linear inequalities with signed changes in price.
   `EnergyExample` checks the ten-vertex obstruction by this descent.
   `OrderedExample` refutes a universal supply of those directions even
   on a prime maximal example. Comparing clipped row deficits restores
   the descent on that graph. `EnergyPartitions` allows partial joins
   between classes of a triangle-free quotient.
   `ThinningDual` proves exact duality for unit-capped nonedge weights.
   `VectorPacking` constructs these weights on interval circulants and
   `BrownianThinning` on all bipartite orientations at three. `MixedExample`
   refutes the two unrestricted mixed-neighborhood hypotheses.
   `SelectorDual` converts pointwise minima over allowed shifted rows
   into one stochastic matrix for all nonnegative Gram tests.
   `SelectorFibers` allows repeated choices of local sinks at three.
   `SelectorPacking` and `SelectorRadius` handle interval circulants and
   substitutions at every cutoff. `SelectorSix` shows why immediate
   successors alone fail at five. `SelectorBlocks` allows partial joins.
   `IndependentPair`, `SeymourPressure` and `SeymourLayers` restrict
   large prices, force adjacency at every two-out row, and quantify
   the separation of the two inverse price vectors at cutoff three.
9. `DirectCH.SpectralEngine` (§5.6 Engine): Pure Mathlib linear-algebra engine
   (orthonormal basis / ellipsoid spectrum + `ComplexSchur` triangularization).
10. `DirectCH.EllipsoidObstruction` (§5.6 Bounds): Sign-change PSD, vector-deletion,
    spectral-gap, all-`K` deletion, and subset-boundary bounds on critical obstructions.
11. `DirectCH.SpectralRefutations` (§5.6 Refutations): Degree-variance, `q₀ > 53/20`,
    AM-GM deletion, complete out-regular `CH(3)` / `BCW(4)` / `q = 5` refutations,
    irregular `E_reg` principal-PSD bound, and weighted HM–AM trace pinching.
12. `DirectCH.PsiFunctional` (§6 / §7.1): The twin functional `Ψ` (`mquadShift`), modular
    substitution, and 100% unconditional `TournamentClosure` (independent of `Φ_q`).
13. `DirectCH.OrientedClosure` (§7.1–§7.2): Non-tournament oriented closures (independent of
    `Φ_q`) — `FLOW-P` for all posets, Weighted BCCT contraction & saturated balanced Conjecture E,
    `C_{3r+1}(1..r)` saturation, arc-peeling monotonicity, universal regular-tournament
    embedding, exact bipartite arc-to-`N₂` degree identities + out-star Hall, and cycle-subgraph
    expansion.
-/

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_no_directCHObstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.literal_CH_of_no_directCHObstruction

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_weighted_Tq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.literal_CH_of_weighted_Tq

/--
info: 'LeanCH.DirectCapstone.DirectCHObstruction.exists_short_walk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.DirectCHObstruction.exists_short_walk

/--
info: 'LeanCH.DirectCapstone.DirectCHObstruction.arc_return' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.DirectCHObstruction.arc_return

/--
info: 'LeanCH.DirectCapstone.DirectCHObstruction.outBall_eq_erase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.DirectCHObstruction.outBall_eq_erase

/--
info: 'LeanCH.DirectCapstone.DirectCHObstruction.no_proper_module' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.DirectCHObstruction.no_proper_module

/--
info: 'LeanCH.DirectCapstone.DirectCHObstruction.paired_residual_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.DirectCHObstruction.paired_residual_identity

/--
info: 'LeanCH.DirectCapstone.DirectCHObstruction.false_of_paired_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.DirectCHObstruction.false_of_paired_bounds

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_paired_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.literal_CH_of_paired_bounds

/--
info: 'LeanCH.DirectCapstone.paired_bounds_of_mSubMatForm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.paired_bounds_of_mSubMatForm_nonneg

/--
info: 'LeanCH.DirectCapstone.DirectCHObstruction.smaller_paired_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DirectCHObstruction.smaller_paired_bounds

/--
info: 'LeanCH.DirectCapstone.cycle_product_paired_weights' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.cycle_product_paired_weights

/--
info: 'LeanCH.DirectCapstone.shortReturnTrim_isQFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.shortReturnTrim_isQFree

/--
info: 'LeanCH.DirectCapstone.shortReturnTrim_paired_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.shortReturnTrim_paired_iff

/--
info: 'LeanCH.DirectCapstone.shortReturnTrim_paired_of_order_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.shortReturnTrim_paired_of_order_le

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_shortReturnTrim_paired' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_shortReturnTrim_paired

/--
info: 'LeanCH.DirectCapstone.shortReturnTrim_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.shortReturnTrim_lipschitz

/--
info: 'LeanCH.DirectCapstone.short_cycle_of_oneSided' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.short_cycle_of_oneSided

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_oneSidedBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_oneSidedBounds

/--
info: 'LeanCH.DirectCapstone.cyclicBlockOut_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.cyclicBlockOut_card

/--
info: 'LeanCH.DirectCapstone.cyclicBlock_isQFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.cyclicBlock_isQFree

/--
info: 'LeanCH.DirectCapstone.not_literal_CH_of_oneSided_integer_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.not_literal_CH_of_oneSided_integer_dual

/--
info: 'LeanCH.DirectCapstone.literal_CH_iff_oneSided_integer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_iff_oneSided_integer

/--
info: 'LeanCH.DirectCapstone.literal_CH_iff_exitCuts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_iff_exitCuts

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_weighted_separators' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_weighted_separators

/--
info: 'LeanCH.DirectCapstone.cyclicBlock_line_le_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.cyclicBlock_line_le_singleton

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_diameter_oneSidedBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_diameter_oneSidedBounds

/--
info: 'LeanCH.DirectCapstone.oneSided_or_not_literal_CH_of_deletions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.oneSided_or_not_literal_CH_of_deletions

/--
info: 'LeanCH.DirectCapstone.literal_CH_iff_diameter_integer_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_iff_diameter_integer_roots

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_degreeWindowNeighborhoodSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_degreeWindowNeighborhoodSum

/--
info: 'LeanCH.DirectCapstone.literal_CH_iff_shortReturnComplete_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_iff_shortReturnComplete_neighborhood

/--
info: 'LeanCH.DirectCapstone.weighted_layer_of_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.weighted_layer_of_transport

/--
info: 'LeanCH.DirectCapstone.vertex_sum_of_no_transitive_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vertex_sum_of_no_transitive_triangle

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_markedWindowBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_markedWindowBounds

/--
info: 'LeanCH.DirectCapstone.oneSided_integer_of_not_indepTriple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.oneSided_integer_of_not_indepTriple

/--
info: 'LeanCH.DirectCapstone.literal_CH_iff_strong_indepTriple_completed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_iff_strong_indepTriple_completed

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_no_leastCounterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_no_leastCounterexample

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.proper_deficiency_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.proper_deficiency_bound

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.order_pinched' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.order_pinched

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.strongly_connected_trim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.strongly_connected_trim

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.complete_exterior_all_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.complete_exterior_all_q

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.exists_localized_anchor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.exists_localized_anchor

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.three_bank_outdeg_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.three_bank_outdeg_cut

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.shared_parent_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.shared_parent_disjoint

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.high_pivot_outN_deficit_at_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.high_pivot_outN_deficit_at_three

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.nonedge_vertex_connectivity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.nonedge_vertex_connectivity

/--
info: 'LeanCH.DirectCapstone.weighted_kBall_doubling_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.weighted_kBall_doubling_even

/--
info: 'LeanCH.DirectCapstone.oai_weighted_snc_of_threeFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.oai_weighted_snc_of_threeFree

/--
info: 'LeanCH.DirectCapstone.oai_cross_bound_of_threeFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.oai_cross_bound_of_threeFree

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_eulerian_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_eulerian_q3

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.q4_good_vertex_ball2_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.q4_good_vertex_ball2_lt

/--
info: 'LeanCH.DirectCapstone.exists_ballAdmissible_nonpos_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_ballAdmissible_nonpos_growth

/--
info: 'LeanCH.DirectCapstone.no_ballStrictGrowth_of_isQFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.no_ballStrictGrowth_of_isQFree

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.ballAdmissible_q3_row_pinning' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.ballAdmissible_q3_row_pinning

/--
info: 'LeanCH.DirectCapstone.asym_pruning' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.asym_pruning

/--
info: 'LeanCH.DirectCapstone.exists_asymAdmissible_nonpos_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_asymAdmissible_nonpos_growth

/--
info: 'LeanCH.DirectCapstone.exists_asymBall_nonpos_growth_of_isQFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_asymBall_nonpos_growth_of_isQFree

/--
info: 'LeanCH.DirectCapstone.ball_subset_deficit_cover_of_arcMinimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.ball_subset_deficit_cover_of_arcMinimal

/--
info: 'LeanCH.DirectCapstone.exists_strictBallSubsetGrowth_blowup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.exists_strictBallSubsetGrowth_blowup

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_no_strictBallSubsetGrowth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.DirectCapstone.literal_CH_of_no_strictBallSubsetGrowth

/--
info: 'LeanCH.DirectCapstone.proper_neighbor_ball_hall_of_arcMinimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.proper_neighbor_ball_hall_of_arcMinimal

/--
info: 'LeanCH.DirectCapstone.neighbor_slots_match_iff_of_proper_hall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.neighbor_slots_match_iff_of_proper_hall

/--
info: 'LeanCH.DirectCapstone.BallReduction.deficit_of_blowup_strict_ball_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.BallReduction.deficit_of_blowup_strict_ball_growth

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_no_maximal_strictBallSubsetGrowth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_no_maximal_strictBallSubsetGrowth

/--
info: 'LeanCH.DirectCapstone.exists_smallBall_nonpos_growth_of_isQFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_smallBall_nonpos_growth_of_isQFree

/--
info: 'LeanCH.DirectCapstone.StrictBallSubsetGrowth.card_lt_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StrictBallSubsetGrowth.card_lt_image

/--
info: 'LeanCH.DirectCapstone.exists_mixed_growth_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_mixed_growth_window

/--
info: 'LeanCH.DirectCapstone.weighted_mixed_ball_sheets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.weighted_mixed_ball_sheets

/--
info: 'LeanCH.DirectCapstone.weighted_asym_pruning' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.weighted_asym_pruning

/--
info: 'LeanCH.DirectCapstone.asymAdmissible_shortReturnComplete_pinning' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.asymAdmissible_shortReturnComplete_pinning

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sullivan_allq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sullivan_allq

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sullivan2_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sullivan2_q3

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sym_odd_allq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sym_odd_allq

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sym3_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sym3_q3

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sym_even_allq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sym_even_allq

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sym4_q4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_sym4_q4

/--
info: 'LeanCH.DirectCapstone.regular4Free_false_of_conjectureE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.regular4Free_false_of_conjectureE

/--
info: 'LeanCH.DirectCapstone.regular4Free_false_of_Mquad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.regular4Free_false_of_Mquad

/--
info: 'LeanCH.DirectCapstone.conjectureE_of_no_transitive_triangle_eulerian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.conjectureE_of_no_transitive_triangle_eulerian

/--
info: 'LeanCH.DirectCapstone.bcw_q4_of_no_transitive_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.bcw_q4_of_no_transitive_triangle

/--
info: 'LeanCH.DirectCapstone.Mquad_transitive_tournament' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Mquad_transitive_tournament

/--
info: 'LeanCH.DirectCapstone.Mquad_of_no_triangle_diamond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Mquad_of_no_triangle_diamond

/--
info: 'LeanCH.DirectCapstone.sullivan_and_sym_of_fisher_tournament' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.sullivan_and_sym_of_fisher_tournament

/--
info: 'LeanCH.DirectCapstone.abelian_cayley_hall_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.abelian_cayley_hall_prime

/--
info: 'LeanCH.DirectCapstone.abelian_cayley_CH_allq_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.abelian_cayley_CH_allq_prime

/--
info: 'LeanCH.DirectCapstone.sullivan2_beta1_outRegular_no_transitive_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.sullivan2_beta1_outRegular_no_transitive_triangle

/--
info: 'LeanCH.DirectCapstone.sullivan2_beta2_outRegular_no_transitive_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.sullivan2_beta2_outRegular_no_transitive_triangle

/--
info: 'LeanCH.DirectCapstone.ch3_outRegular_no_transitive_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ch3_outRegular_no_transitive_triangle

/--
info: 'LeanCH.DirectCapstone.Mquad_weak_order_tournament' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Mquad_weak_order_tournament

/--
info: 'LeanCH.DirectCapstone.Mquad_support_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Mquad_support_monotone

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_weighted_sullivan2_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_weighted_sullivan2_q3

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_weighted_sym3_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_weighted_sym3_q3

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_weighted_sym4_q4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_weighted_sym4_q4

/--
info: 'LeanCH.DirectCapstone.regular4Free_false_of_mquadShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.regular4Free_false_of_mquadShift

/--
info: 'LeanCH.DirectCapstone.mquadShift_subst_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_subst_eq

/--
info: 'LeanCH.DirectCapstone.mquadShift_subst_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_subst_nonneg

/--
info: 'LeanCH.DirectCapstone.mquadShift_arc2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_arc2

/--
info: 'LeanCH.DirectCapstone.mquadShift_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_empty

/--
info: 'LeanCH.DirectCapstone.mquadShift_of_conjectureE_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_of_conjectureE_nonneg

/--
info: 'LeanCH.DirectCapstone.mquadShift_of_threeCycleCovered_tournament' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_of_threeCycleCovered_tournament

/--
info: 'LeanCH.DirectCapstone.mquadShift_tournament_of_freeArc_matching' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_tournament_of_freeArc_matching

/--
info: 'LeanCH.DirectCapstone.mquadShift_tournament_of_atMostOne_freeArc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_tournament_of_atMostOne_freeArc

/--
info: 'LeanCH.DirectCapstone.mquadShift_prime_Nposet_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_prime_Nposet_five

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_normUsqShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_normUsqShift

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_posNormUsq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.false_of_posNormUsq

/--
info: 'LeanCH.DirectCapstone.normUsqShift_subst_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_subst_eq

/--
info: 'LeanCH.DirectCapstone.normUsqShift_cycle_q_plus_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_cycle_q_plus_one

/--
info: 'LeanCH.DirectCapstone.normUsq_q3_eq_mquad_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsq_q3_eq_mquad_decomposition

/--
info: 'LeanCH.DirectCapstone.normUsqShift_of_weighted_arc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_of_weighted_arc_le

/--
info: 'LeanCH.DirectCapstone.normUsqShift_q2_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_q2_nonneg

/--
info: 'LeanCH.DirectCapstone.normUsqShift_q3_of_weighted_conjE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_q3_of_weighted_conjE

/--
info: 'LeanCH.DirectCapstone.normUsqShift_support_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_support_monotone

/--
info: 'LeanCH.DirectCapstone.normUsqShift_outClosed_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_outClosed_ge

/--
info: 'LeanCH.DirectCapstone.posNormUsq_extremal_diregular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.posNormUsq_extremal_diregular

/--
info: 'LeanCH.DirectCapstone.normUsqShift_extremal_diregular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_extremal_diregular

/--
info: 'LeanCH.DirectCapstone.normUsqShift_extremal_spectral_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_extremal_spectral_gap

/--
info: 'LeanCH.DirectCapstone.posNormUsq_extremal_spectral_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.posNormUsq_extremal_spectral_gap

/--
info: 'LeanCH.DirectCapstone.normUsqShift_cycle_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_cycle_ge

/--
info: 'LeanCH.DirectCapstone.normUsqShift_arc2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_arc2

/--
info: 'LeanCH.DirectCapstone.normUsqShift_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_empty

/--
info: 'LeanCH.DirectCapstone.normUsq_of_vectorNormUsq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsq_of_vectorNormUsq

/--
info: 'LeanCH.DirectCapstone.vectorNormUsq_q2_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsq_q2_nonneg

/--
info: 'LeanCH.DirectCapstone.normUsqShift_of_diregular_spectral_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_of_diregular_spectral_gap

/--
info: 'LeanCH.DirectCapstone.normUsqShift_of_partition_perm_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_of_partition_perm_cover

/--
info: 'LeanCH.DirectCapstone.vectorNormUsq_of_doublyStochastic_PA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsq_of_doublyStochastic_PA

/--
info: 'LeanCH.DirectCapstone.normUsqShift_of_doublyStochastic_PA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_of_doublyStochastic_PA

/--
info: 'LeanCH.DirectCapstone.normUsqShift_tightCirculant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_tightCirculant

/--
info: 'LeanCH.DirectCapstone.vectorNormUsq_intervalCirculant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsq_intervalCirculant

/--
info: 'LeanCH.DirectCapstone.normUsqShift_intervalCirculant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_intervalCirculant

/--
info: 'LeanCH.DirectCapstone.mquadShift_of_balanced_tournament_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_of_balanced_tournament_signed

/--
info: 'LeanCH.DirectCapstone.normUsqShift_eq_mSubMatForm_add_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_eq_mSubMatForm_add_sq

/--
info: 'LeanCH.DirectCapstone.mSubMatForm_le_normUsqShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mSubMatForm_le_normUsqShift

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_normUsq_at_W' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_normUsq_at_W

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_vectorNormUsq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_vectorNormUsq

/--
info: 'LeanCH.DirectCapstone.vectorNormUsq_of_contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsq_of_contraction

/--
info: 'LeanCH.DirectCapstone.subDoublyStochastic_isContraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.subDoublyStochastic_isContraction

/--
info: 'LeanCH.DirectCapstone.normUsqShift_of_sink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_of_sink

/--
info: 'LeanCH.DirectCapstone.vectorNormUsq_of_sink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsq_of_sink

/--
info: 'LeanCH.DirectCapstone.mquadShift_transitive_tournament' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_transitive_tournament

/--
info: 'LeanCH.DirectCapstone.mquadShift_weak_order_tournament' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_weak_order_tournament

/--
info: 'LeanCH.DirectCapstone.sullivan2_outRegular_no_transitive_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.sullivan2_outRegular_no_transitive_triangle

/--
info: 'LeanCH.DirectCapstone.ch3_of_minOut_minIn_snc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ch3_of_minOut_minIn_snc

/--
info: 'LeanCH.DirectCapstone.normUsqShift_q3_of_no_transitive_triangle_eulerian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_q3_of_no_transitive_triangle_eulerian

/--
info: 'LeanCH.DirectCapstone.mquadShift_of_no_transitive_triangle_eulerian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mquadShift_of_no_transitive_triangle_eulerian

/--
info: 'LeanCH.DirectCapstone.posNormUsq_of_doublyStochastic_PA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.posNormUsq_of_doublyStochastic_PA

/--
info: 'LeanCH.DirectCapstone.posNormUsq_intervalCirculant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.posNormUsq_intervalCirculant

/--
info: 'LeanCH.DirectCapstone.vectorNormUsq_of_symContraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsq_of_symContraction

/--
info: 'LeanCH.DirectCapstone.vectorNormUsq_of_symDoublyStochastic_PA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsq_of_symDoublyStochastic_PA

/--
info: 'LeanCH.DirectCapstone.vectorNormUsq_of_gram_arc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsq_of_gram_arc_le

/--
info: 'LeanCH.DirectCapstone.vectorNormUsqShift_at_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsqShift_at_sum

/--
info: 'LeanCH.DirectCapstone.vectorNormUsqShift_eq_mSubMatForm_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsqShift_eq_mSubMatForm_sum

/--
info: 'LeanCH.DirectCapstone.substWeight_gram_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.substWeight_gram_nonneg

/--
info: 'LeanCH.DirectCapstone.vectorNormUsqShift_subst_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsqShift_subst_eq

/--
info: 'LeanCH.DirectCapstone.vectorNormUsqShift_outClosed_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsqShift_outClosed_ge

/--
info: 'LeanCH.DirectCapstone.vectorNormUsqShift_of_sink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsqShift_of_sink

/--
info: 'LeanCH.DirectCapstone.tightCirculant_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.tightCirculant_zero_iff

/--
info: 'LeanCH.DirectCapstone.normUsqShift_pos_of_proper_extremal_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_pos_of_proper_extremal_support

/--
info: 'LeanCH.DirectCapstone.mem_exteriorSet_iff_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mem_exteriorSet_iff_dom

/--
info: 'LeanCH.DirectCapstone.exteriorSet_inter_image_card_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exteriorSet_inter_image_card_le_one

/--
info: 'LeanCH.DirectCapstone.image_subset_image_exteriorSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.image_subset_image_exteriorSet

/--
info: 'LeanCH.DirectCapstone.exteriorSet_twoStep_card_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exteriorSet_twoStep_card_le_two

/--
info: 'LeanCH.DirectCapstone.StrictBallSubsetGrowth.exterior_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StrictBallSubsetGrowth.exterior_dichotomy

/--
info: 'LeanCH.DirectCapstone.StrictBallSubsetGrowth.exists_dominator_of_small_outdeg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StrictBallSubsetGrowth.exists_dominator_of_small_outdeg

/--
info: 'LeanCH.DirectCapstone.exists_contraction_leftInv_of_normUsq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_contraction_leftInv_of_normUsq_nonneg

/--
info: 'LeanCH.DirectCapstone.mSubMatForm_eq_centered_var_add_rankOneDefect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mSubMatForm_eq_centered_var_add_rankOneDefect

/--
info: 'LeanCH.DirectCapstone.normUsqShift_of_equalized_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_of_equalized_row

/--
info: 'LeanCH.DirectCapstone.smallRow_of_posNormUsqShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.smallRow_of_posNormUsqShift

/--
info: 'LeanCH.DirectCapstone.outdeg_bound_of_posNormUsqShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.outdeg_bound_of_posNormUsqShift

/--
info: 'LeanCH.DirectCapstone.four_mul_adj_sq_eq_nonedge_add_skew_add_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.four_mul_adj_sq_eq_nonedge_add_skew_add_comm

/--
info: 'LeanCH.DirectCapstone.four_mul_adj_sq_normal_eulerian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.four_mul_adj_sq_normal_eulerian

/--
info: 'LeanCH.DirectCapstone.normUsqShift_of_normal_diregular_nonedge_skew_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_of_normal_diregular_nonedge_skew_gap

/--
info: 'LeanCH.DirectCapstone.normUsqShift_eq_liftMat_sq_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_eq_liftMat_sq_sub

/--
info: 'LeanCH.DirectCapstone.vectorNormUsqShift_eq_liftMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsqShift_eq_liftMat

/--
info: 'LeanCH.DirectCapstone.vectorNormUsqShift_of_liftSymContraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsqShift_of_liftSymContraction

/--
info: 'LeanCH.DirectCapstone.exists_liftContraction_leftInv_of_normUsqShift_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_liftContraction_leftInv_of_normUsqShift_nonneg

/--
info: 'LeanCH.DirectCapstone.normUsqShiftPos_le_normUsqShiftR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftPos_le_normUsqShiftR

/--
info: 'LeanCH.DirectCapstone.normUsqShiftPos_antitone_arcs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftPos_antitone_arcs

/--
info: 'LeanCH.DirectCapstone.normUsqShiftPos_le_matBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftPos_le_matBox

/--
info: 'LeanCH.DirectCapstone.normUsqShiftPos_eq_matBox_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftPos_eq_matBox_attained

/--
info: 'LeanCH.DirectCapstone.normUsqShiftMat_q2_nonneg_of_matBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftMat_q2_nonneg_of_matBox

/--
info: 'LeanCH.DirectCapstone.normUsqShiftPos_q2_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftPos_q2_nonneg

/--
info: 'LeanCH.DirectCapstone.normUsqShiftPos_support_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftPos_support_monotone

/--
info: 'LeanCH.DirectCapstone.normUsqShiftPos_subst_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftPos_subst_ge

/--
info: 'LeanCH.DirectCapstone.normUsqShiftPos_reverse_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftPos_reverse_duality

/--
info: 'LeanCH.DirectCapstone.liftMatR_transpose_eq_revAdj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.liftMatR_transpose_eq_revAdj

/--
info: 'LeanCH.DirectCapstone.normUsqShiftR_eq_liftMatR_sq_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftR_eq_liftMatR_sq_sub

/--
info: 'LeanCH.DirectCapstone.normUsqShiftR_psd_iff_revAdj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShiftR_psd_iff_revAdj

/--
info: 'LeanCH.DirectCapstone.normUsqShift_psd_iff_revAdj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.normUsqShift_psd_iff_revAdj

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.exists_liftContraction_leftInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.exists_liftContraction_leftInv

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.nonedge_mutual_dist2_at_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.nonedge_mutual_dist2_at_q3

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_no_purePSDCriticalObstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_no_purePSDCriticalObstruction

/--
info: 'LeanCH.DirectCapstone.DegreeProduct.other_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DegreeProduct.other_pos

/--
info: 'LeanCH.DirectCapstone.DegreeProduct.pairMass_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DegreeProduct.pairMass_pos

/--
info: 'LeanCH.DirectCapstone.DegreeProduct.clipped_of_frac' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DegreeProduct.clipped_of_frac

/--
info: 'LeanCH.DirectCapstone.DegreeProduct.outward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DegreeProduct.outward

/--
info: 'LeanCH.DirectCapstone.DegreeProduct.of_frac' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DegreeProduct.of_frac

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.pairMass_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.pairMass_eq

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.out_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.out_balance

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.in_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.in_balance

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.strict_degrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.strict_degrees

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.not_degreeProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.not_degreeProduct

/--
info: 'LeanCH.DirectCapstone.frac_iff_degreeProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.frac_iff_degreeProduct

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_degreeProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_degreeProduct

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.child_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.child_product

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.strict_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.strict_cut

/--
info: 'LeanCH.DirectCapstone.DegreeProduct.fail_iff_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DegreeProduct.fail_iff_linear

/--
info: 'LeanCH.DirectCapstone.DegreeProduct.fail_iff_integer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DegreeProduct.fail_iff_integer

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_integer_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_integer_pair

/--
info: 'LeanCH.DirectCapstone.DegreeProduct.of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DegreeProduct.of_certificate

/--
info: 'LeanCH.DirectCapstone.DegreeProduct.iff_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DegreeProduct.iff_certificate

/--
info: 'LeanCH.DirectCapstone.DegreeProduct.of_integer_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DegreeProduct.of_integer_certificate

/--
info: 'LeanCH.DirectCapstone.DegreeProduct.prime_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DegreeProduct.prime_eight

/--
info: 'LeanCH.DirectCapstone.DegreeProduct.gap_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DegreeProduct.gap_left

/--
info: 'LeanCH.DirectCapstone.DegreeProduct.gap_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DegreeProduct.gap_right

/--
info: 'LeanCH.DirectCapstone.DegreeProduct.gap_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DegreeProduct.gap_transpose

/--
info: 'LeanCH.DirectCapstone.Endpoint.minimax' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Endpoint.minimax

/--
info: 'LeanCH.DirectCapstone.Endpoint.marginal_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Endpoint.marginal_nonneg

/--
info: 'LeanCH.DirectCapstone.Endpoint.marginal_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Endpoint.marginal_sum

/--
info: 'LeanCH.DirectCapstone.Endpoint.marginal_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Endpoint.marginal_eval

/--
info: 'LeanCH.DirectCapstone.Endpoint.test_iff_coupling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Endpoint.test_iff_coupling

/--
info: 'LeanCH.DirectCapstone.Endpoint.Coupling.degreeProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Endpoint.Coupling.degreeProduct

/--
info: 'LeanCH.DirectCapstone.arc_no_short_return' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.arc_no_short_return

/--
info: 'LeanCH.DirectCapstone.free_of_arc_separation' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.free_of_arc_separation

/--
info: 'LeanCH.DirectCapstone.arcTest_iff_coupling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.arcTest_iff_coupling

/--
info: 'LeanCH.DirectCapstone.ArcTest.degreeProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcTest.degreeProduct

/--
info: 'LeanCH.DirectCapstone.DegreeProduct.subgraph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DegreeProduct.subgraph

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_maximal_arcTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_maximal_arcTest

/--
info: 'LeanCH.DirectCapstone.distant_of_arc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.distant_of_arc

/--
info: 'LeanCH.DirectCapstone.distant_iff_arc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.distant_iff_arc

/--
info: 'LeanCH.DirectCapstone.DistanceTest.subgraph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DistanceTest.subgraph

/--
info: 'LeanCH.DirectCapstone.distanceTest_iff_arcTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.distanceTest_iff_arcTest

/--
info: 'LeanCH.DirectCapstone.maximal_arcTest_iff_distanceTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.maximal_arcTest_iff_distanceTest

/--
info: 'LeanCH.DirectCapstone.DistanceTest.degreeProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DistanceTest.degreeProduct

/--
info: 'LeanCH.DirectCapstone.arcTest_of_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.arcTest_of_packing

/--
info: 'LeanCH.DirectCapstone.CycleExterior.twice_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.twice_exterior

/--
info: 'LeanCH.DirectCapstone.CycleExterior.order_of_branch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.order_of_branch

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.branch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.branch

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.three_halves_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.three_halves_order

/--
info: 'LeanCH.DirectCapstone.maximal_core_of_first_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.maximal_core_of_first_failure

/--
info: 'LeanCH.DirectCapstone.mSubFracCopos_of_twice_order_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mSubFracCopos_of_twice_order_lt

/--
info: 'LeanCH.DirectCapstone.degreeProduct_of_twice_order_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.degreeProduct_of_twice_order_lt

/--
info: 'LeanCH.DirectCapstone.CycleExterior.contact_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.contact_gap

/--
info: 'LeanCH.DirectCapstone.CycleExterior.spacing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.spacing

/--
info: 'LeanCH.DirectCapstone.CycleExterior.short_successors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.short_successors

/--
info: 'LeanCH.DirectCapstone.CycleExterior.certificate_of_singletons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.certificate_of_singletons

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.double_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.double_order

/--
info: 'LeanCH.DirectCapstone.mSubFracCopos_le_twice_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mSubFracCopos_le_twice_cutoff

/--
info: 'LeanCH.DirectCapstone.degreeProduct_le_twice_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.degreeProduct_le_twice_cutoff

/--
info: 'LeanCH.DirectCapstone.CycleExterior.reachable_sink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.reachable_sink

/--
info: 'LeanCH.DirectCapstone.CycleExterior.seed_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.seed_limit

/--
info: 'LeanCH.DirectCapstone.CycleExterior.boundary_spacing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.boundary_spacing

/--
info: 'LeanCH.DirectCapstone.CycleExterior.index_return' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.index_return

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.edge_excess_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.edge_excess_bound

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.boundary_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.boundary_excess

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.eliminate_sparse_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.eliminate_sparse_boundary

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_extreme_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_extreme_row

/--
info: 'LeanCH.DirectCapstone.CycleExterior.chain_lengths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.chain_lengths

/--
info: 'LeanCH.DirectCapstone.CycleExterior.chain_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.chain_bound

/--
info: 'LeanCH.DirectCapstone.CycleExterior.extreme_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.extreme_chain

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_boundary

/--
info: 'LeanCH.DirectCapstone.mSubFracCopos_le_twice_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mSubFracCopos_le_twice_add_one

/--
info: 'LeanCH.DirectCapstone.degreeProduct_le_twice_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.degreeProduct_le_twice_add_one

/--
info: 'LeanCH.DirectCapstone.weighted_vertex_le_twice_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.weighted_vertex_le_twice_add_one

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_degree_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_degree_le_two

/--
info: 'LeanCH.DirectCapstone.two_in_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.two_in_regular

/--
info: 'LeanCH.DirectCapstone.sharp_two_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.sharp_two_regular

/--
info: 'LeanCH.DirectCapstone.sharp_two_spectral_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.sharp_two_spectral_gap

/--
info: 'LeanCH.DirectCapstone.sharp_two_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.sharp_two_complete

/--
info: 'LeanCH.DirectCapstone.SuccessorCover.free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SuccessorCover.free

/--
info: 'LeanCH.DirectCapstone.SuccessorCover.class_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SuccessorCover.class_bound

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_successor_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_successor_cover

/--
info: 'LeanCH.DirectCapstone.CycleContacts.dist' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.dist

/--
info: 'LeanCH.DirectCapstone.CycleContacts.unit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.unit

/--
info: 'LeanCH.DirectCapstone.CycleContacts.next_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.next_val

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.Full.shift' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.Full.shift

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.Full.first' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.Full.first

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.Full.second' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.Full.second

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.consecutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.consecutive

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.full_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.full_unique

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.row_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.row_cap

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.ledger' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.ledger

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.cross_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.cross_count

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.preceding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.preceding

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Ring.walk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Ring.walk

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Ring.advance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Ring.advance

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Ring.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Ring.inj

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Ring.chordless' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Ring.chordless

/--
info: 'LeanCH.DirectCapstone.CycleContacts.cross_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.cross_dist

/--
info: 'LeanCH.DirectCapstone.CycleContacts.count_between_cycles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.count_between_cycles

/--
info: 'LeanCH.DirectCapstone.CycleContacts.opposite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.opposite

/--
info: 'LeanCH.DirectCapstone.CycleContacts.opposite_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.opposite_in

/--
info: 'LeanCH.DirectCapstone.CycleContacts.switches_of_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.switches_of_pair

/--
info: 'LeanCH.DirectCapstone.CycleContacts.within' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.within

/--
info: 'LeanCH.DirectCapstone.CycleContacts.between' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.between

/--
info: 'LeanCH.DirectCapstone.CycleContacts.row_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.row_partition

/--
info: 'LeanCH.DirectCapstone.CycleContacts.partition_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.partition_count

/--
info: 'LeanCH.DirectCapstone.CycleContacts.order_of_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.order_of_partition

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_cycle_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_cycle_partition

/--
info: 'LeanCH.DirectCapstone.paired_singletons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.paired_singletons

/--
info: 'LeanCH.DirectCapstone.paired_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.paired_excess

/--
info: 'LeanCH.DirectCapstone.weighted_degrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.weighted_degrees

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.arc_price_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.arc_price_loss

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.edge_excess_of_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.edge_excess_of_transport

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.transport_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.transport_boundary

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.edge_excess_of_overlaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.edge_excess_of_overlaps

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.two_overlap_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.two_overlap_boundary

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.triangle_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.triangle_L

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.triangle_M' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.triangle_M

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.full_width_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.full_width_one

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.all_active' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.all_active

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.Incoming.active' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.Incoming.active

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.Incoming.flip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.Incoming.flip

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.Incoming.shift' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.Incoming.shift

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.Incoming.mirror' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.Incoming.mirror

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.count_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.count_shift

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.count_mirror' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.count_mirror

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.anchor_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.anchor_at_zero

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.opposite_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.opposite_single

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.all_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.all_rows

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.directed_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.directed_equality

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.combined_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.combined_count

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Cover.sum_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Cover.sum_rows

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Cover.sum_cols' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Cover.sum_cols

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Cover.back' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Cover.back

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Cover.incoming' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Cover.incoming

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Cover.count_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Cover.count_out

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Cover.count_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Cover.count_edges

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Cover.out_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Cover.out_sum

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Cover.in_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Cover.in_sum

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Cover.of_prices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Cover.of_prices

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Cover.of_full_prices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Cover.of_full_prices

/--
info: 'LeanCH.DirectCapstone.CycleContacts.two_cycle_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.two_cycle_count

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.pair_order_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.pair_order_edges

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_disjoint_large' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_disjoint_large

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_pair_of_price_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_pair_of_price_rule

/--
info: 'LeanCH.DirectCapstone.CycleExterior.sequence_of_walk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.sequence_of_walk

/--
info: 'LeanCH.DirectCapstone.CycleExterior.segment' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.segment

/--
info: 'LeanCH.DirectCapstone.CycleExterior.exit_bounds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.exit_bounds

/--
info: 'LeanCH.DirectCapstone.CycleExterior.many_seeds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.many_seeds

/--
info: 'LeanCH.DirectCapstone.CycleExterior.cycle_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.cycle_data

/--
info: 'LeanCH.DirectCapstone.CycleExterior.region_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.region_count

/--
info: 'LeanCH.DirectCapstone.CycleExterior.split_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.split_count

/--
info: 'LeanCH.DirectCapstone.CycleExterior.mem_exteriorBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.mem_exteriorBall

/--
info: 'LeanCH.DirectCapstone.CycleExterior.exteriorBall_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.exteriorBall_mono

/--
info: 'LeanCH.DirectCapstone.CycleExterior.jump_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.jump_distance

/--
info: 'LeanCH.DirectCapstone.CycleExterior.ball_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.ball_escape

/--
info: 'LeanCH.DirectCapstone.CycleExterior.growing_balls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.growing_balls

/--
info: 'LeanCH.DirectCapstone.CycleExterior.seed_alternative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.seed_alternative

/--
info: 'LeanCH.DirectCapstone.CycleExterior.sharp_balls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.sharp_balls

/--
info: 'LeanCH.DirectCapstone.CycleExterior.sharp_routes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.sharp_routes

/--
info: 'LeanCH.DirectCapstone.CycleExterior.mem_cycleLayer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.mem_cycleLayer

/--
info: 'LeanCH.DirectCapstone.CycleExterior.layer_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.layer_minimal

/--
info: 'LeanCH.DirectCapstone.CycleExterior.layer_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.layer_unique

/--
info: 'LeanCH.DirectCapstone.CycleExterior.on_cycleLayer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.on_cycleLayer

/--
info: 'LeanCH.DirectCapstone.CycleExterior.beyond_spacing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.beyond_spacing

/--
info: 'LeanCH.DirectCapstone.CycleExterior.before_last' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.before_last

/--
info: 'LeanCH.DirectCapstone.CycleExterior.strip_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.strip_chain

/--
info: 'LeanCH.DirectCapstone.CycleExterior.tight_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.tight_chain

/--
info: 'LeanCH.DirectCapstone.CycleExterior.find_tight_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.find_tight_chain

/--
info: 'LeanCH.DirectCapstone.CycleExterior.follow_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.follow_chain

/--
info: 'LeanCH.DirectCapstone.CycleExterior.after_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.after_chain

/--
info: 'LeanCH.DirectCapstone.CycleExterior.last_layer_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.last_layer_iff

/--
info: 'LeanCH.DirectCapstone.CycleExterior.alternate_predecessor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.alternate_predecessor

/--
info: 'LeanCH.DirectCapstone.CycleExterior.short_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.short_chain

/--
info: 'LeanCH.DirectCapstone.CycleExterior.not_one_spare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.not_one_spare

/--
info: 'LeanCH.DirectCapstone.CycleExterior.not_long_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.not_long_chain

/--
info: 'LeanCH.DirectCapstone.CycleExterior.tight_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.tight_length

/--
info: 'LeanCH.DirectCapstone.CycleExterior.horizontal_successors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.horizontal_successors

/--
info: 'LeanCH.DirectCapstone.CycleExterior.singleton_predecessors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.singleton_predecessors

/--
info: 'LeanCH.DirectCapstone.CycleExterior.next_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.next_layer

/--
info: 'LeanCH.DirectCapstone.CycleExterior.terminal_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.terminal_exclusion

/--
info: 'LeanCH.DirectCapstone.CycleExterior.late_singletons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.late_singletons

/--
info: 'LeanCH.DirectCapstone.CycleExterior.singleton_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.singleton_count

/--
info: 'LeanCH.DirectCapstone.CycleExterior.no_singletons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.no_singletons

/--
info: 'LeanCH.DirectCapstone.CycleExterior.via_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.via_two

/--
info: 'LeanCH.DirectCapstone.CycleExterior.first_layer_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.first_layer_iff

/--
info: 'LeanCH.DirectCapstone.CycleExterior.needs_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.needs_first

/--
info: 'LeanCH.DirectCapstone.CycleExterior.both_last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.both_last

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.exists_tight_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.exists_tight_chain

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.cubic_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.cubic_rows

/--
info: 'LeanCH.DirectCapstone.CycleExterior.as_ring' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.as_ring

/--
info: 'LeanCH.DirectCapstone.CycleExterior.rings_of_switch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.rings_of_switch

/--
info: 'LeanCH.DirectCapstone.CycleExterior.first_targets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.first_targets

/--
info: 'LeanCH.DirectCapstone.CycleExterior.forced_reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.forced_reverse

/--
info: 'LeanCH.DirectCapstone.CycleExterior.cubic_switch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.cubic_switch

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.disjoint_cycles_of_no_singletons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.disjoint_cycles_of_no_singletons

/--
info: 'LeanCH.DirectCapstone.maximal_core_extending' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.maximal_core_extending

/--
info: 'LeanCH.DirectCapstone.CycleContacts.Pattern.small_prices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleContacts.Pattern.small_prices

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_disjoint_cycles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_disjoint_cycles

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.singleton_at_two_cycles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.singleton_at_two_cycles

/--
info: 'LeanCH.DirectCapstone.frac_at_two_cycles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.frac_at_two_cycles

/--
info: 'LeanCH.DirectCapstone.CycleExterior.source_internal_of_erase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.source_internal_of_erase

/--
info: 'LeanCH.DirectCapstone.CycleExterior.source_internal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.source_internal

/--
info: 'LeanCH.DirectCapstone.CycleExterior.Wide.via_second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.Wide.via_second

/--
info: 'LeanCH.DirectCapstone.CycleExterior.Wide.source_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.Wide.source_path

/--
info: 'LeanCH.DirectCapstone.CycleExterior.Wide.chosen_paths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.Wide.chosen_paths

/--
info: 'LeanCH.DirectCapstone.CycleExterior.Wide.rings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.Wide.rings

/--
info: 'LeanCH.DirectCapstone.CycleExterior.wide_of_tight_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.wide_of_tight_chain

/--
info: 'LeanCH.DirectCapstone.CycleExterior.internal_permutation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.internal_permutation

/--
info: 'LeanCH.DirectCapstone.CycleExterior.four_targets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.four_targets

/--
info: 'LeanCH.DirectCapstone.CycleExterior.WideData.four_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.WideData.four_shape

/--
info: 'LeanCH.DirectCapstone.CycleExterior.Cubic.fork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.Cubic.fork

/--
info: 'LeanCH.DirectCapstone.CycleExterior.Fork.ends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.Fork.ends

/--
info: 'LeanCH.DirectCapstone.CycleExterior.Ends.three_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.Ends.three_certificate

/--
info: 'LeanCH.DirectCapstone.CycleExterior.Ends.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.Ends.unique

/--
info: 'LeanCH.DirectCapstone.CycleExterior.Ends.branch_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.Ends.branch_bound

/--
info: 'LeanCH.DirectCapstone.CycleExterior.Ends.saving' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.Ends.saving

/--
info: 'LeanCH.DirectCapstone.CycleExterior.charge_chains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.charge_chains

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.wideData_of_positive_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.wideData_of_positive_chain

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.disjoint_cycles_of_sourced_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.disjoint_cycles_of_sourced_chain

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.disjoint_cycles_of_positive_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.disjoint_cycles_of_positive_chain

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_lone_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_lone_four

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.disjoint_cycles_of_positive_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.disjoint_cycles_of_positive_tight

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_ends_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_ends_three

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.short_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.short_complete

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_double' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_double

/--
info: 'LeanCH.DirectCapstone.mSubFracCopos_le_twice_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mSubFracCopos_le_twice_add_two

/--
info: 'LeanCH.DirectCapstone.degreeProduct_le_twice_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.degreeProduct_le_twice_add_two

/--
info: 'LeanCH.DirectCapstone.weighted_vertex_le_twice_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.weighted_vertex_le_twice_add_two

/--
info: 'LeanCH.DirectCapstone.BlockCover.compress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.BlockCover.compress

/--
info: 'LeanCH.DirectCapstone.BlockCover.low_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.BlockCover.low_row

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_small_principal_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_small_principal_rank

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_small_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_small_rank

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_fractional_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_fractional_blocks

/--
info: 'LeanCH.DirectCapstone.BlockCover.permutation_of_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.BlockCover.permutation_of_full

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_small_cycle_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_small_cycle_packing

/--
info: 'LeanCH.DirectCapstone.CycleExterior.bypass_free' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.bypass_free

/--
info: 'LeanCH.DirectCapstone.CycleExterior.bypass_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.bypass_rows

/--
info: 'LeanCH.DirectCapstone.CycleExterior.seeded_sink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.seeded_sink

/--
info: 'LeanCH.DirectCapstone.CycleExterior.region_degree_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.region_degree_count

/--
info: 'LeanCH.DirectCapstone.CycleExterior.growth_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.growth_budget

/--
info: 'LeanCH.DirectCapstone.CycleExterior.second_ball_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.second_ball_lower

/--
info: 'LeanCH.DirectCapstone.CycleExterior.endpoint_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.endpoint_budget

/--
info: 'LeanCH.DirectCapstone.CycleExterior.chain_on_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.chain_on_cycle

/--
info: 'LeanCH.DirectCapstone.CycleExterior.chain_degree_tradeoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.chain_degree_tradeoff

/--
info: 'LeanCH.DirectCapstone.CycleExterior.chain_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.chain_order

/--
info: 'LeanCH.DirectCapstone.CycleExterior.cycle_degree_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.cycle_degree_order

/--
info: 'LeanCH.DirectCapstone.CycleExterior.antichain_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.antichain_order

/--
info: 'LeanCH.DirectCapstone.CycleExterior.covered_degree_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.covered_degree_order

/--
info: 'LeanCH.DirectCapstone.CycleExterior.covered_minimum_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.covered_minimum_order

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.chain_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.chain_order

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.order_of_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.order_of_minimum

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.order_of_minima' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.order_of_minima

/--
info: 'LeanCH.DirectCapstone.frac_of_minimum_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.frac_of_minimum_order

/--
info: 'LeanCH.DirectCapstone.frac_min_three_at_twice_add_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.frac_min_three_at_twice_add_three

/--
info: 'LeanCH.DirectCapstone.low_row_of_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.low_row_of_box

/--
info: 'LeanCH.DirectCapstone.low_degrees_at_twice_add_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.low_degrees_at_twice_add_three

/--
info: 'LeanCH.DirectCapstone.DegreeProduct.ceil_preserves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DegreeProduct.ceil_preserves

/--
info: 'LeanCH.DirectCapstone.CycleExterior.bypass_lift' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.bypass_lift

/--
info: 'LeanCH.DirectCapstone.UnitLoads.failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.failure

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.signed_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.signed_positive

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.strict_direction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.strict_direction

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.invertible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.invertible

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.solve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.solve

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.balanced

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.cutoff

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.order

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.price

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.price_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.price_lt_one

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.branch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.branch

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.separate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.separate

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.pair_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.pair_cycle

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.cycle_of_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.cycle_of_two

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Failure.not_CH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Failure.not_CH

/--
info: 'LeanCH.DirectCapstone.UnitLoads.failure_of_not_CH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.failure_of_not_CH

/--
info: 'LeanCH.DirectCapstone.UnitLoads.least' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.least

/--
info: 'LeanCH.DirectCapstone.UnitLoads.tight_of_not_CH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.tight_of_not_CH

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.covered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.covered

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.separate_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.separate_out

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.min_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.min_in

/--
info: 'LeanCH.DirectCapstone.UnitLoads.inversePrices_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.inversePrices_row

/--
info: 'LeanCH.DirectCapstone.UnitLoads.inversePrices_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.inversePrices_eq

/--
info: 'LeanCH.DirectCapstone.literal_CH_iff_inverse_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_iff_inverse_mass

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Prior.outward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Prior.outward

/--
info: 'LeanCH.DirectCapstone.UnitLoads.integer_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.integer_shift

/--
info: 'LeanCH.DirectCapstone.UnitLoads.prescribe_except' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.prescribe_except

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Prior.rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Prior.rigidity

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Prior.shared_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Prior.shared_strict

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Visits.walk.append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Visits.walk.append

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Visits.walk.underlying' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Visits.walk.underlying

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Visits.zero_visits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Visits.zero_visits

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Visits.lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Visits.lift

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Visits.Many.free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Visits.Many.free

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Visits.Many.full_exits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Visits.Many.full_exits

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Visits.Many.unit_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Visits.Many.unit_row

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Visits.Many.source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Visits.Many.source

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Visits.Many.shared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Visits.Many.shared

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.trace_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.trace_bound

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.visit_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.visit_bound

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.strict_visit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.strict_visit

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Visits.cycle_of_few' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Visits.cycle_of_few

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.cycle_concentration' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.cycle_concentration

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.price_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.price_pair

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.common_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.common_cycle

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.no_low_head' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.no_low_head

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.robust_contacts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.robust_contacts

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.positive_part_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.positive_part_mass

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.load_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.load_cost

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.clip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.clip

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.inverseLoad_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.inverseLoad_row

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.inverseLoad_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.inverseLoad_cost

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.inverse_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.inverse_cut

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.inverse_maximum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.inverse_maximum

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.inverse_equilibrium_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.inverse_equilibrium_iff

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.inverse_column_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.inverse_column_cut

/--
info: 'LeanCH.DirectCapstone.ConeSigns.active_score' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ConeSigns.active_score

/--
info: 'LeanCH.DirectCapstone.ConeSigns.inactive_score' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ConeSigns.inactive_score

/--
info: 'LeanCH.DirectCapstone.ConeSigns.det_replace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ConeSigns.det_replace

/--
info: 'LeanCH.DirectCapstone.ConeSigns.sign_pos_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ConeSigns.sign_pos_mul

/--
info: 'LeanCH.DirectCapstone.ConeSigns.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ConeSigns.split

/--
info: 'LeanCH.DirectCapstone.ConeSigns.test_vector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ConeSigns.test_vector

/--
info: 'LeanCH.DirectCapstone.ConeSigns.cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ConeSigns.cancellation

/--
info: 'LeanCH.DirectCapstone.ConeSigns.centered_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ConeSigns.centered_det

/--
info: 'LeanCH.DirectCapstone.ConeSigns.centered_score' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ConeSigns.centered_score

/--
info: 'LeanCH.DirectCapstone.ConeSigns.negative_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ConeSigns.negative_det

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.cheaper_except' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.cheaper_except

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.det_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.det_negative

/--
info: 'LeanCH.DirectCapstone.UnitLoads.mem_covers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.mem_covers

/--
info: 'LeanCH.DirectCapstone.UnitLoads.det_cycle_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.det_cycle_count

/--
info: 'LeanCH.DirectCapstone.UnitLoads.cover_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.cover_length

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.cover_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.cover_parity

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.odd_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.odd_cover

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.hamiltonian

/--
info: 'LeanCH.DirectCapstone.CycleExterior.strict_region_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CycleExterior.strict_region_count

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Exchange.residual_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Exchange.residual_pos

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Exchange.credit_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Exchange.credit_sum

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Exchange.credit_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Exchange.credit_total

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Exchange.loss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Exchange.loss

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.exchange_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.exchange_bound

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.exchange_arc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.exchange_arc

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Exchange.mem_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Exchange.mem_exterior

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Exchange.open_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Exchange.open_exterior

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Exchange.count_on_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Exchange.count_on_cycle

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Exchange.sum_contacts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Exchange.sum_contacts

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Exchange.surplus_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Exchange.surplus_split

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Exchange.reversed_ring' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Exchange.reversed_ring

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Exchange.reverse_walk' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Exchange.reverse_walk

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.exterior_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.exterior_lower

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.exterior_ancestor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.exterior_ancestor

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.exterior_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.exterior_total

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.exterior_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.exterior_upper

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.exterior_through' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.exterior_through

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.exterior_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.exterior_partition

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.positive_in_region' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.positive_in_region

/--
info: 'LeanCH.DirectCapstone.PairSelection.internal_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PairSelection.internal_bound

/--
info: 'LeanCH.DirectCapstone.PairSelection.internal_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PairSelection.internal_strict

/--
info: 'LeanCH.DirectCapstone.PairSelection.untouched_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PairSelection.untouched_bound

/--
info: 'LeanCH.DirectCapstone.PairSelection.independent_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PairSelection.independent_pair

/--
info: 'LeanCH.DirectCapstone.PairSelection.adjacent_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PairSelection.adjacent_deficit

/--
info: 'LeanCH.DirectCapstone.PairSelection.adjacent_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PairSelection.adjacent_price

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.nonadjacent_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.nonadjacent_price

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.nonadjacent_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.nonadjacent_price

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.nonadjacent_dual_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.nonadjacent_dual_price

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.two_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.two_adjacent

/--
info: 'LeanCH.DirectCapstone.UnitLoads.mem_heavyHeads' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.mem_heavyHeads

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.adjacent_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.adjacent_price

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.common_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.common_price

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.late_doubles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.late_doubles

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.late_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.late_exists

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.late_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.late_growth

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.no_late_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.no_late_cycle

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.two_light' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.two_light

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.heavy_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.heavy_adjacent

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.heavy_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.heavy_card

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.mass_of_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.mass_of_hits

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.two_row_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.two_row_mass

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.last_heavy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.last_heavy

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.high_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.high_rows

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.two_row_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.two_row_split

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.score_load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.score_load

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.kernel_parents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.kernel_parents

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.strict_or_dominating' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.strict_or_dominating

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.raised_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.raised_witness

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.scaled_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.scaled_gap

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.different' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.different

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.imbalance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.imbalance

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Pressure.exists_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Pressure.exists_dual

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Pressure.Dual.in_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Pressure.Dual.in_nn

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Pressure.Dual.out_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Pressure.Dual.out_nn

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Pressure.Dual.gap_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Pressure.Dual.gap_nn

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Pressure.Dual.step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Pressure.Dual.step

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Pressure.Dual.predecessor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Pressure.Dual.predecessor

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Pressure.two_layer_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Pressure.two_layer_cost

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Pressure.simultaneous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Pressure.simultaneous

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.imbalance_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.imbalance_bound

/--
info: 'LeanCH.DirectCapstone.PairSelection.internal_bound_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PairSelection.internal_bound_nonneg

/--
info: 'LeanCH.DirectCapstone.UnitLoads.shiftFailure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.shiftFailure

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Failure.shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Failure.shift

/--
info: 'LeanCH.DirectCapstone.UnitLoads.shiftFirst_of_not_CH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.shiftFirst_of_not_CH

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.boundary

/--
info: 'LeanCH.DirectCapstone.UnitLoads.shiftMat_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.shiftMat_apply

/--
info: 'LeanCH.DirectCapstone.UnitLoads.shiftMat_load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.shiftMat_load

/--
info: 'LeanCH.DirectCapstone.UnitLoads.shiftMat_reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.shiftMat_reverse

/--
info: 'LeanCH.DirectCapstone.UnitLoads.shiftInverse_reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.shiftInverse_reverse

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.signed_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.signed_nonneg

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.invertible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.invertible

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.mul_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.mul_inverse

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.inverse_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.inverse_mul

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.column' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.column

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.inverse_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.inverse_nonneg

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.column_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.column_pos

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.reverse

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.row

/--
info: 'LeanCH.DirectCapstone.UnitLoads.zero_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.zero_coordinate

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.zero_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.zero_entry

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.offdiag_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.offdiag_pos

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.entry_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.entry_pos

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.deletion_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.deletion_equality

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.row_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.row_sum

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.rectangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.rectangle

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.weak_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.weak_boundary

/--
info: 'LeanCH.DirectCapstone.UnitLoads.mem_bank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.mem_bank

/--
info: 'LeanCH.DirectCapstone.UnitLoads.mem_bankPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.mem_bankPair

/--
info: 'LeanCH.DirectCapstone.UnitLoads.bank_reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.bank_reverse

/--
info: 'LeanCH.DirectCapstone.UnitLoads.bankPair_reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.bankPair_reverse

/--
info: 'LeanCH.DirectCapstone.UnitLoads.bank_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.bank_disjoint

/--
info: 'LeanCH.DirectCapstone.UnitLoads.bank_anticomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.bank_anticomplete

/--
info: 'LeanCH.DirectCapstone.UnitLoads.bank_rotation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.bank_rotation

/--
info: 'LeanCH.DirectCapstone.UnitLoads.BankCount.outward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.BankCount.outward

/--
info: 'LeanCH.DirectCapstone.UnitLoads.BankCount.nonedge_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.BankCount.nonedge_sum

/--
info: 'LeanCH.DirectCapstone.UnitLoads.BankCount.excess_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.BankCount.excess_identity

/--
info: 'LeanCH.DirectCapstone.UnitLoads.BankCount.unit_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.BankCount.unit_identity

/--
info: 'LeanCH.DirectCapstone.UnitLoads.BankCount.excess_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.BankCount.excess_lower

/--
info: 'LeanCH.DirectCapstone.UnitLoads.BankCount.large_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.BankCount.large_pair

/--
info: 'LeanCH.DirectCapstone.UnitLoads.First.exists_heavy_banks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.First.exists_heavy_banks

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.exists_heavy_banks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.exists_heavy_banks

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.exists_heavy_banks_reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.exists_heavy_banks_reverse

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Tight.both_banks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Tight.both_banks

/--
info: 'LeanCH.DirectCapstone.UnitLoads.BankCount.shifted_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.BankCount.shifted_cap

/--
info: 'LeanCH.DirectCapstone.UnitLoads.BankCount.shifted_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.BankCount.shifted_excess

/--
info: 'LeanCH.DirectCapstone.UnitLoads.BankCount.shifted_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.BankCount.shifted_pair

/--
info: 'LeanCH.DirectCapstone.UnitLoads.BankCount.scaled_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.BankCount.scaled_pair

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.bank_distribution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.bank_distribution

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.minimal_subgraph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.minimal_subgraph

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.extend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.extend

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.erase_arc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.erase_arc

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.added_arc_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.added_arc_bound

/--
info: 'LeanCH.DirectCapstone.UnitLoads.shiftMinimal_of_not_CH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.shiftMinimal_of_not_CH

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftMinimal.arc_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftMinimal.arc_bound

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftMinimal.reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftMinimal.reverse

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftMinimal.incoming_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftMinimal.incoming_le

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftMinimal.outgoing_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftMinimal.outgoing_le

/--
info: 'LeanCH.DirectCapstone.UnitLoads.SquareCount.second_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.SquareCount.second_moment

/--
info: 'LeanCH.DirectCapstone.UnitLoads.SquareCount.square_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.SquareCount.square_lower

/--
info: 'LeanCH.DirectCapstone.UnitLoads.SquareCount.nonedge_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.SquareCount.nonedge_lt

/--
info: 'LeanCH.DirectCapstone.UnitLoads.SquareCount.abundant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.SquareCount.abundant

/--
info: 'LeanCH.DirectCapstone.UnitLoads.SquareCount.large_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.SquareCount.large_product

/--
info: 'LeanCH.DirectCapstone.UnitLoads.SquareCount.mem_moves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.SquareCount.mem_moves

/--
info: 'LeanCH.DirectCapstone.UnitLoads.SquareCount.moves_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.SquareCount.moves_symm

/--
info: 'LeanCH.DirectCapstone.UnitLoads.SquareCount.moves_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.SquareCount.moves_loop

/--
info: 'LeanCH.DirectCapstone.UnitLoads.SquareCount.moves_nonedge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.SquareCount.moves_nonedge

/--
info: 'LeanCH.DirectCapstone.UnitLoads.SquareCount.moves_no_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.SquareCount.moves_no_triangle

/--
info: 'LeanCH.DirectCapstone.UnitLoads.SquareCount.sum_missingPairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.SquareCount.sum_missingPairs

/--
info: 'LeanCH.DirectCapstone.UnitLoads.SquareCount.sum_moves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.SquareCount.sum_moves

/--
info: 'LeanCH.DirectCapstone.UnitLoads.SquareCount.recurrent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.SquareCount.recurrent

/--
info: 'LeanCH.DirectCapstone.UnitLoads.SquareCount.retained_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.SquareCount.retained_product

/--
info: 'LeanCH.DirectCapstone.UnitLoads.SquareCount.bank_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.SquareCount.bank_mono

/--
info: 'LeanCH.DirectCapstone.UnitLoads.SquareCount.moves_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.SquareCount.moves_mono

/--
info: 'LeanCH.DirectCapstone.UnitLoads.SquareCount.many_of_min_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.SquareCount.many_of_min_degree

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_sparse_squares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_sparse_squares

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.has_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.has_exit

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Pressure.mem_freshParents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Pressure.mem_freshParents

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Pressure.exists_expanding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Pressure.exists_expanding

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Pressure.Expanding.incoming_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Pressure.Expanding.incoming_le

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Pressure.Expanding.dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Pressure.Expanding.dual

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Pressure.exists_expanding_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Pressure.exists_expanding_dual

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Pressure.exists_dual_incoming' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Pressure.exists_dual_incoming

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.mem_active' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.mem_active

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.mem_parents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.mem_parents

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.mem_children' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.mem_children

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.mem_missing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.mem_missing

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.mem_closedIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.mem_closedIn

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.mem_bottom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.mem_bottom

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Clique.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Clique.mono

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.LocalTournaments.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.LocalTournaments.mono

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Clique.source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Clique.source

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.data_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.data_exists

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.no_self' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.no_self

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.asym' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.asym

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.distinct' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.distinct

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.split

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.degree

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.nonempty

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.supported' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.supported

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.in_active' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.in_active

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.out_active' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.out_active

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.missing_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.missing_mass

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.in_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.in_nonempty

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.via_active' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.via_active

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Clique.acyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Clique.acyclic

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.closed_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.closed_card

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.no_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.no_triangle

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.avoids' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.avoids

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.common_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.common_parent

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.no_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.no_cover

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.parents_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.parents_nonempty

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.bottom_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.bottom_nonempty

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.no_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.no_exit

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.partner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.partner

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.rotation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.rotation

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Rotation.next' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Rotation.next

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Rotation.pred' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Rotation.pred

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Rotation.side' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Rotation.side

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Rotation.saturated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Rotation.saturated

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Rotation.across' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Rotation.across

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Rotation.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Rotation.transfer

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Rotation.third' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Rotation.third

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Rotation.consecutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Rotation.consecutive

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Rotation.no_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Rotation.no_exterior

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Rotation.clique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Rotation.clique

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.all_bottom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.all_bottom

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.uniform

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.incoming_cliques' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.incoming_cliques

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.both_directions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.both_directions

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.all_heads' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.all_heads

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.contradiction

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.order_of_tied_neighborhoods' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.order_of_tied_neighborhoods

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_tied_neighborhoods' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_tied_neighborhoods

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Interval.far_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Interval.far_iff

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Interval.free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Interval.free

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Interval.Far.symm' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Interval.Far.symm

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Interval.Far.no_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Interval.Far.no_parent

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Interval.Far.disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Interval.Far.disjoint

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Interval.split_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Interval.split_gaps

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Interval.Gap.far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Interval.Gap.far

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Interval.Gap.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Interval.Gap.cross

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Interval.before_start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Interval.before_start

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Interval.before_twice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Interval.before_twice

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Interval.three_starts' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Interval.three_starts

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Interval.unique_end' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Interval.unique_end

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Interval.start_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Interval.start_step

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Interval.Far.to_start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Interval.Far.to_start

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Interval.to_next' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Interval.to_next

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Interval.Gap.to_next' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Interval.Gap.to_next

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Interval.clique_end' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Interval.clique_end

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Interval.gap_clique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Interval.gap_clique

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.mem_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.mem_hits

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.reverse_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.reverse_inside

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.class_mass_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.class_mass_on

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.class_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.class_mass

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.no_common_head' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.no_common_head

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.outside_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.outside_pair

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.parents_clique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.parents_clique

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.place' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.place

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.placed_arc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.placed_arc

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.project' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.project

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Partition.reverse_arc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Partition.reverse_arc

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Partition.windows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Partition.windows

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.partition_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.partition_descent

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.IntervalOn.equal_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.IntervalOn.equal_mass

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.IntervalOn.on_active' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.IntervalOn.on_active

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.IntervalOn.extend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.IntervalOn.extend

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Nested.order_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Nested.order_inside

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.order_of_nested' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.order_of_nested

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_nested_ties' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_nested_ties

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Representation.lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Representation.lift

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Representation.paths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Representation.paths

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Representation.no_absorption' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Representation.no_absorption

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Representation.bypass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Representation.bypass

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Representation.strong' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Representation.strong

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Data.prime_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Data.prime_quotient

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Representation.price_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Representation.price_sum

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Representation.price_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Representation.price_pos

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Representation.price_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Representation.price_total

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Representation.expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Representation.expansion

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Representation.balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Representation.balance

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Representation.prime_tie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Representation.prime_tie

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.Representation.cyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.Representation.cyclic

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.exceptional_of_near_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.exceptional_of_near_regular

/--
info: 'LeanCH.DirectCapstone.literal_CH3_near_regular_of_prime_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_near_regular_of_prime_classification

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.reverse_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.ActiveInterval.reverse_witness

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.IntervalOn.window_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.IntervalOn.window_constant

/--
info: 'LeanCH.DirectCapstone.TiedNeighborhoods.prime_representation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TiedNeighborhoods.prime_representation

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.mem_exits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.mem_exits

/--
info: 'LeanCH.DirectCapstone.Contact.offset_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.offset_zero

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.supporting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.supporting

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.Supports.expanding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.Supports.expanding

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.Supports.opposite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.Supports.opposite

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.mass

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.weak_coupled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.weak_coupled

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.coupled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.coupled

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.Coupled.twice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.Coupled.twice

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.Coupled.eliminate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.Coupled.eliminate

/--
info: 'LeanCH.DirectCapstone.Contact.offset_lt' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.offset_lt

/--
info: 'LeanCH.DirectCapstone.Contact.offset_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.offset_step

/--
info: 'LeanCH.DirectCapstone.Contact.offset_shift' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.offset_shift

/--
info: 'LeanCH.DirectCapstone.Contact.Level.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Level.nonempty

/--
info: 'LeanCH.DirectCapstone.Contact.Level.offset_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Level.offset_mass

/--
info: 'LeanCH.DirectCapstone.Contact.Level.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Level.total

/--
info: 'LeanCH.DirectCapstone.Contact.Level.no_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Level.no_step

/--
info: 'LeanCH.DirectCapstone.Contact.Level.shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Level.shape

/--
info: 'LeanCH.DirectCapstone.Contact.inside_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.inside_iff

/--
info: 'LeanCH.DirectCapstone.Contact.confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.confined

/--
info: 'LeanCH.DirectCapstone.Contact.small_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.small_interior

/--
info: 'LeanCH.DirectCapstone.Contact.no_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.no_gaps

/--
info: 'LeanCH.DirectCapstone.Contact.Zone.all_parents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Zone.all_parents

/--
info: 'LeanCH.DirectCapstone.Contact.Zone.intermediary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Zone.intermediary

/--
info: 'LeanCH.DirectCapstone.Contact.Zone.profiles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Zone.profiles

/--
info: 'LeanCH.DirectCapstone.Contact.Zone.singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Zone.singleton

/--
info: 'LeanCH.DirectCapstone.Contact.root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.root

/--
info: 'LeanCH.DirectCapstone.Contact.clear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.clear

/--
info: 'LeanCH.DirectCapstone.Contact.routes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.routes

/--
info: 'LeanCH.DirectCapstone.Contact.Routes.send' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Routes.send

/--
info: 'LeanCH.DirectCapstone.Contact.Routes.receive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Routes.receive

/--
info: 'LeanCH.DirectCapstone.Contact.mem_part' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.mem_part

/--
info: 'LeanCH.DirectCapstone.Contact.Routes.zone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Routes.zone

/--
info: 'LeanCH.DirectCapstone.Contact.mass_before' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.mass_before

/--
info: 'LeanCH.DirectCapstone.Contact.Window.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Window.unique

/--
info: 'LeanCH.DirectCapstone.Contact.Window.outside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Window.outside

/--
info: 'LeanCH.DirectCapstone.Contact.own_of_smaller' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.own_of_smaller

/--
info: 'LeanCH.DirectCapstone.Contact.Tree.parents_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Tree.parents_nonempty

/--
info: 'LeanCH.DirectCapstone.Contact.Level.project_arc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Level.project_arc

/--
info: 'LeanCH.DirectCapstone.Contact.Projected.join' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Projected.join

/--
info: 'LeanCH.DirectCapstone.Contact.Projected.tight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Projected.tight

/--
info: 'LeanCH.DirectCapstone.Contact.Tree.projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Tree.projection

/--
info: 'LeanCH.DirectCapstone.Contact.tight_of_reverse_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.tight_of_reverse_tree

/--
info: 'LeanCH.DirectCapstone.Contact.no_reverse_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.no_reverse_tree

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.prime_tie_of_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.prime_tie_of_positive

/--
info: 'LeanCH.DirectCapstone.Contact.Law.cell_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Law.cell_law

/--
info: 'LeanCH.DirectCapstone.Contact.Level.reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Level.reverse

/--
info: 'LeanCH.DirectCapstone.Contact.Tree.reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Tree.reverse

/--
info: 'LeanCH.DirectCapstone.Contact.Law.divide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Law.divide

/--
info: 'LeanCH.DirectCapstone.Contact.Division.sum_massAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Division.sum_massAt

/--
info: 'LeanCH.DirectCapstone.Contact.Division.card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Division.card_le

/--
info: 'LeanCH.DirectCapstone.Contact.Division.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Division.positive

/--
info: 'LeanCH.DirectCapstone.Contact.Division.expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Division.expansion

/--
info: 'LeanCH.DirectCapstone.Contact.Division.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Division.lower

/--
info: 'LeanCH.DirectCapstone.Contact.Division.prime_tie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Division.prime_tie

/--
info: 'LeanCH.DirectCapstone.Contact.Classified.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Classified.mono

/--
info: 'LeanCH.DirectCapstone.Contact.Division.level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Division.level

/--
info: 'LeanCH.DirectCapstone.Contact.Law.level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Law.level

/--
info: 'LeanCH.DirectCapstone.Contact.Level.smaller' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Level.smaller

/--
info: 'LeanCH.DirectCapstone.Contact.Law.tree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Law.tree

/--
info: 'LeanCH.DirectCapstone.Contact.reverse_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.reverse_law

/--
info: 'LeanCH.DirectCapstone.Contact.tree_of_smaller' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.tree_of_smaller

/--
info: 'LeanCH.DirectCapstone.Contact.projection_of_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.projection_of_weak

/--
info: 'LeanCH.DirectCapstone.Contact.full_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.full_support

/--
info: 'LeanCH.DirectCapstone.Contact.reverse_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.reverse_prime

/--
info: 'LeanCH.DirectCapstone.Contact.opposite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.opposite

/--
info: 'LeanCH.DirectCapstone.Contact.primitive_of_exceptional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.primitive_of_exceptional

/--
info: 'LeanCH.DirectCapstone.Contact.primitive_iff_exceptional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.primitive_iff_exceptional

/--
info: 'LeanCH.DirectCapstone.literal_CH3_near_regular_of_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_near_regular_of_primitive

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.restricted_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.restricted_support

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.coupled_of_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.coupled_of_support

/--
info: 'LeanCH.DirectCapstone.Contact.tight_of_successor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.tight_of_successor

/--
info: 'LeanCH.DirectCapstone.Contact.Repeats.next' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Repeats.next

/--
info: 'LeanCH.DirectCapstone.Contact.Repeats.equal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Repeats.equal

/--
info: 'LeanCH.DirectCapstone.Contact.equal_on_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.equal_on_orbit

/--
info: 'LeanCH.DirectCapstone.Contact.next_holes_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.next_holes_subset

/--
info: 'LeanCH.DirectCapstone.Contact.SinkStep.subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.SinkStep.subset

/--
info: 'LeanCH.DirectCapstone.Contact.tight_of_sink_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.tight_of_sink_cycle

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.minimum_no_sink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.minimum_no_sink

/--
info: 'LeanCH.DirectCapstone.Contact.reverse_interval' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.reverse_interval

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.reverse

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.supported_everywhere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.supported_everywhere

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.no_improvement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.no_improvement

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.delete_of_proper_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.delete_of_proper_max

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.neighborhood_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.neighborhood_outside

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.neighborhood_exits_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.neighborhood_exits_subset

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.neighborhood_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.neighborhood_identity

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.neighborhood_le_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.neighborhood_le_defect

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.neighborhood_of_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.neighborhood_of_defect

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.neighborhood_tight_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.neighborhood_tight_defect

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.neighborhood_tight_exits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.neighborhood_tight_exits

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.defect_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.defect_max

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.full_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.full_boundary

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.full_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.full_defect

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.balanced

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.triple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.triple

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.nonpositive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.nonpositive

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.same

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.delete_of_set_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.delete_of_set_max

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.mem_common' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.mem_common

/--
info: 'LeanCH.DirectCapstone.Contact.family_of_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.family_of_weak

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.out_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.out_nonempty

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.family' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.family

/--
info: 'LeanCH.DirectCapstone.Contact.allParents_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.allParents_iff

/--
info: 'LeanCH.DirectCapstone.Contact.full_crossings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.full_crossings

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.external_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.external_parent

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.parents_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.parents_small

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.mem_reachCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.mem_reachCut

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.reachCut_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.reachCut_mono

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.reachCut_union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.reachCut_union

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.defect_eq_reachCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.defect_eq_reachCut

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.defect_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.defect_inter

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.common_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.common_subset

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.common_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.common_tight

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.common_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.common_cover

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.common_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.common_nonempty

/--
info: 'LeanCH.DirectCapstone.SeymourCuts.common_exits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCuts.common_exits

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.setDefect_le_exits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.setDefect_le_exits

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.second_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.second_boundary

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.boundary_decreases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.boundary_decreases

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.unique_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.unique_parent

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.sink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.sink

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.impossible

/--
info: 'LeanCH.DirectCapstone.Contact.no_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.no_primitive

/--
info: 'LeanCH.DirectCapstone.Contact.no_exceptional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.no_exceptional

/--
info: 'LeanCH.DirectCapstone.Contact.prime_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.prime_classification

/--
info: 'LeanCH.DirectCapstone.Contact.classified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.classified

/--
info: 'LeanCH.DirectCapstone.Contact.Law.interval_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Law.interval_tree

/--
info: 'LeanCH.DirectCapstone.literal_CH3_near_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_near_regular

/--
info: 'LeanCH.DirectCapstone.Contact.Tree.cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Tree.cap

/--
info: 'LeanCH.DirectCapstone.Contact.coupled_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.coupled_cap

/--
info: 'LeanCH.DirectCapstone.Contact.shifted_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.shifted_certificate

/--
info: 'LeanCH.DirectCapstone.Contact.small_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.small_row

/--
info: 'LeanCH.DirectCapstone.Contact.everywhere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.everywhere

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.no_base_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.no_base_three

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_weighted_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_weighted_balance

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_degree_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_degree_balance

/--
info: 'LeanCH.DirectCapstone.Contact.Primitive.shift_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Primitive.shift_unique

/--
info: 'LeanCH.DirectCapstone.Contact.outgoing_part' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.outgoing_part

/--
info: 'LeanCH.DirectCapstone.Contact.coupled_reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.coupled_reverse

/--
info: 'LeanCH.DirectCapstone.Contact.transpose_load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.transpose_load

/--
info: 'LeanCH.DirectCapstone.Contact.paired_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.paired_equality

/--
info: 'LeanCH.DirectCapstone.Contact.Tree.scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Tree.scale

/--
info: 'LeanCH.DirectCapstone.Contact.Tree.price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Tree.price

/--
info: 'LeanCH.DirectCapstone.Contact.Tree.loads' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Tree.loads

/--
info: 'LeanCH.DirectCapstone.Contact.Tree.weak' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Tree.weak

/--
info: 'LeanCH.DirectCapstone.Contact.proportional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.proportional

/--
info: 'LeanCH.DirectCapstone.Contact.tree_of_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.tree_of_fit

/--
info: 'LeanCH.DirectCapstone.Contact.tree_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.tree_iff

/--
info: 'LeanCH.DirectCapstone.Contact.Tree.reweight_parents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Tree.reweight_parents

/--
info: 'LeanCH.DirectCapstone.Contact.Tree.reweight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Tree.reweight

/--
info: 'LeanCH.DirectCapstone.Contact.Tree.of_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Tree.of_base

/--
info: 'LeanCH.DirectCapstone.Contact.rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.rigidity

/--
info: 'LeanCH.DirectCapstone.Contact.tree_iff_both' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.tree_iff_both

/--
info: 'LeanCH.DirectCapstone.Contact.extremal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.extremal

/--
info: 'LeanCH.DirectCapstone.Contact.regular_iff_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.regular_iff_tree

/--
info: 'LeanCH.DirectCapstone.Contact.saddle_of_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.saddle_of_base

/--
info: 'LeanCH.DirectCapstone.Contact.Saddle.unique_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Saddle.unique_forward

/--
info: 'LeanCH.DirectCapstone.Contact.Saddle.unique_reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Saddle.unique_reverse

/--
info: 'LeanCH.DirectCapstone.Contact.block_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.block_projection

/--
info: 'LeanCH.DirectCapstone.Contact.exists_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.exists_block

/--
info: 'LeanCH.DirectCapstone.Contact.band_of_many' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.band_of_many

/--
info: 'LeanCH.DirectCapstone.Contact.band_parents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.band_parents

/--
info: 'LeanCH.DirectCapstone.Contact.band_parents_short' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.band_parents_short

/--
info: 'LeanCH.DirectCapstone.Contact.advantage_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.advantage_split

/--
info: 'LeanCH.DirectCapstone.Contact.saturated_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.saturated_subset

/--
info: 'LeanCH.DirectCapstone.Contact.ahead' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.ahead

/--
info: 'LeanCH.DirectCapstone.Contact.behind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.behind

/--
info: 'LeanCH.DirectCapstone.Contact.Block.next_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Block.next_mass

/--
info: 'LeanCH.DirectCapstone.Contact.Block.farCells_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Block.farCells_mass

/--
info: 'LeanCH.DirectCapstone.Contact.Block.no_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Block.no_cross

/--
info: 'LeanCH.DirectCapstone.Contact.Block.last_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Block.last_cost

/--
info: 'LeanCH.DirectCapstone.Contact.EndsAt.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.EndsAt.unique

/--
info: 'LeanCH.DirectCapstone.Contact.Block.ends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Block.ends

/--
info: 'LeanCH.DirectCapstone.Contact.Block.restrict_advantage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Block.restrict_advantage

/--
info: 'LeanCH.DirectCapstone.Contact.Block.exact_contacts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Block.exact_contacts

/--
info: 'LeanCH.DirectCapstone.Contact.Represents.incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Represents.incomplete

/--
info: 'LeanCH.DirectCapstone.Contact.Block.two_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Block.two_cells

/--
info: 'LeanCH.DirectCapstone.Contact.district_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.district_iff

/--
info: 'LeanCH.DirectCapstone.Contact.district_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.district_disjoint

/--
info: 'LeanCH.DirectCapstone.Contact.Block.included' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Block.included

/--
info: 'LeanCH.DirectCapstone.Contact.Block.external_parents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Block.external_parents

/--
info: 'LeanCH.DirectCapstone.Contact.before_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.before_count

/--
info: 'LeanCH.DirectCapstone.Contact.tally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.tally

/--
info: 'LeanCH.DirectCapstone.Contact.locate_receiver' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.locate_receiver

/--
info: 'LeanCH.DirectCapstone.Contact.locate_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.locate_one

/--
info: 'LeanCH.DirectCapstone.Contact.locate_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.locate_restrict

/--
info: 'LeanCH.DirectCapstone.Contact.Block.proper_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Block.proper_cell

/--
info: 'LeanCH.DirectCapstone.Contact.Block.combine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.Block.combine

/--
info: 'LeanCH.DirectCapstone.Contact.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.locate

/--
info: 'LeanCH.DirectCapstone.Contact.active_advantage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.active_advantage

/--
info: 'LeanCH.DirectCapstone.Contact.small_row_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.small_row_nonnegative

/--
info: 'LeanCH.DirectCapstone.Contact.below_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.below_acyclic

/--
info: 'LeanCH.DirectCapstone.Contact.below_of_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Contact.below_of_first

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.no_nonzero_base_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.no_nonzero_base_three

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_nonnegative_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_nonnegative_balance

/--
info: 'LeanCH.DirectCapstone.PathPrune.mem_arrows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.mem_arrows

/--
info: 'LeanCH.DirectCapstone.PathPrune.mem_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.mem_gaps

/--
info: 'LeanCH.DirectCapstone.PathPrune.mem_second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.mem_second

/--
info: 'LeanCH.DirectCapstone.PathPrune.mem_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.mem_charge

/--
info: 'LeanCH.DirectCapstone.PathPrune.second_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.second_subset

/--
info: 'LeanCH.DirectCapstone.PathPrune.charge_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.charge_subset

/--
info: 'LeanCH.DirectCapstone.PathPrune.separate_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.separate_empty

/--
info: 'LeanCH.DirectCapstone.PathPrune.prune_directed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.prune_directed

/--
info: 'LeanCH.DirectCapstone.PathPrune.prune_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.prune_on

/--
info: 'LeanCH.DirectCapstone.PathPrune.prune' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.prune

/--
info: 'LeanCH.DirectCapstone.PathPrune.row_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.row_mem

/--
info: 'LeanCH.DirectCapstone.PathPrune.reach_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.reach_mem

/--
info: 'LeanCH.DirectCapstone.PathPrune.row_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.row_total

/--
info: 'LeanCH.DirectCapstone.PathPrune.pair_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.pair_rows

/--
info: 'LeanCH.DirectCapstone.PathPrune.repeat_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.repeat_iff

/--
info: 'LeanCH.DirectCapstone.PathPrune.repeat_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.repeat_size

/--
info: 'LeanCH.DirectCapstone.PathPrune.lift_free' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.lift_free

/--
info: 'LeanCH.DirectCapstone.PathPrune.repeat_arrows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.repeat_arrows

/--
info: 'LeanCH.DirectCapstone.PathPrune.repeat_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.repeat_charge

/--
info: 'LeanCH.DirectCapstone.PathPrune.fiberAll_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.fiberAll_mem

/--
info: 'LeanCH.DirectCapstone.PathPrune.fiberAll_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.fiberAll_size

/--
info: 'LeanCH.DirectCapstone.PathPrune.row_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.row_price

/--
info: 'LeanCH.DirectCapstone.PathPrune.copy_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.copy_price

/--
info: 'LeanCH.DirectCapstone.PathPrune.repeat_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.repeat_closed

/--
info: 'LeanCH.DirectCapstone.PathPrune.repeat_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.repeat_mono

/--
info: 'LeanCH.DirectCapstone.PathPrune.repeat_separate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.repeat_separate

/--
info: 'LeanCH.DirectCapstone.PathPrune.integer_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.integer_bound

/--
info: 'LeanCH.DirectCapstone.PathPrune.scale_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.scale_pair

/--
info: 'LeanCH.DirectCapstone.PathPrune.scaled_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.scaled_bound

/--
info: 'LeanCH.DirectCapstone.PathPrune.weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.weighted

/--
info: 'LeanCH.DirectCapstone.PathPrune.weighted_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.weighted_gaps

/--
info: 'LeanCH.DirectCapstone.PathPrune.mass_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.mass_mono

/--
info: 'LeanCH.DirectCapstone.PathPrune.mass_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.mass_diff

/--
info: 'LeanCH.DirectCapstone.PathPrune.attaining' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.attaining

/--
info: 'LeanCH.DirectCapstone.PathPrune.mass_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.mass_flip

/--
info: 'LeanCH.DirectCapstone.PathPrune.unused' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.unused

/--
info: 'LeanCH.DirectCapstone.PathPrune.reverse_payment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.reverse_payment

/--
info: 'LeanCH.DirectCapstone.PathPrune.arc_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.arc_rows

/--
info: 'LeanCH.DirectCapstone.PathPrune.gap_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.gap_rows

/--
info: 'LeanCH.DirectCapstone.PathPrune.excess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.excess

/--
info: 'LeanCH.DirectCapstone.PathPrune.Paid.small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Paid.small

/--
info: 'LeanCH.DirectCapstone.PathPrune.Paid.row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Paid.row

/--
info: 'LeanCH.DirectCapstone.PathPrune.equalizer_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.equalizer_gap

/--
info: 'LeanCH.DirectCapstone.PathPrune.forward_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.forward_exact

/--
info: 'LeanCH.DirectCapstone.PathPrune.no_payment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.no_payment

/--
info: 'LeanCH.DirectCapstone.PathPrune.full_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.full_sum

/--
info: 'LeanCH.DirectCapstone.PathPrune.gain_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.gain_at

/--
info: 'LeanCH.DirectCapstone.PathPrune.partial_pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.partial_pressure

/--
info: 'LeanCH.DirectCapstone.PathPrune.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.pressure

/--
info: 'LeanCH.DirectCapstone.PathPrune.row_of_no_partial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.row_of_no_partial

/--
info: 'LeanCH.DirectCapstone.PathPrune.lowRows_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.lowRows_eq

/--
info: 'LeanCH.DirectCapstone.PathPrune.lowRows_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.lowRows_nonempty

/--
info: 'LeanCH.DirectCapstone.PathPrune.shortfall_pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.shortfall_pressure

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_small_shortfall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_small_shortfall

/--
info: 'LeanCH.DirectCapstone.PathPrune.first_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.first_three

/--
info: 'LeanCH.DirectCapstone.PathPrune.TestThrough.no_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.TestThrough.no_shift

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_path_payment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_path_payment

/--
info: 'LeanCH.DirectCapstone.PathPrune.mem_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.mem_ends

/--
info: 'LeanCH.DirectCapstone.PathPrune.prune_corners' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.prune_corners

/--
info: 'LeanCH.DirectCapstone.PathPrune.mem_targets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.mem_targets

/--
info: 'LeanCH.DirectCapstone.PathPrune.Corners.integer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Corners.integer

/--
info: 'LeanCH.DirectCapstone.PathPrune.Corners.scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Corners.scaled

/--
info: 'LeanCH.DirectCapstone.PathPrune.Corners.weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Corners.weighted

/--
info: 'LeanCH.DirectCapstone.PathPrune.Corners.two_prices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Corners.two_prices

/--
info: 'LeanCH.DirectCapstone.PathPrune.arc_corners' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.arc_corners

/--
info: 'LeanCH.DirectCapstone.PathPrune.mixed_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.mixed_gaps

/--
info: 'LeanCH.DirectCapstone.PathPrune.ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.ratio

/--
info: 'LeanCH.DirectCapstone.PathPrune.distinct_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.distinct_nonneg

/--
info: 'LeanCH.DirectCapstone.PathPrune.gap_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.gap_mass

/--
info: 'LeanCH.DirectCapstone.PathPrune.ratio_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.ratio_excess

/--
info: 'LeanCH.DirectCapstone.PathPrune.leave_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.leave_mass

/--
info: 'LeanCH.DirectCapstone.PathPrune.child_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.child_ratio

/--
info: 'LeanCH.DirectCapstone.PathPrune.total_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.total_margin

/--
info: 'LeanCH.DirectCapstone.PathPrune.margin_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.margin_bound

/--
info: 'LeanCH.DirectCapstone.PathPrune.small_of_children' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.small_of_children

/--
info: 'LeanCH.DirectCapstone.PathPrune.weighted_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.weighted_cubic

/--
info: 'LeanCH.DirectCapstone.PathPrune.weighted_342702' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.weighted_342702

/--
info: 'LeanCH.DirectCapstone.PathPrune.weighted_cubic_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.weighted_cubic_lt

/--
info: 'LeanCH.DirectCapstone.PathPrune.order_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.order_cubic

/--
info: 'LeanCH.DirectCapstone.PathPrune.order_342702' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.order_342702

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_cubic

/--
info: 'LeanCH.DirectCapstone.literal_CH3_342702' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_342702

/--
info: 'LeanCH.DirectCapstone.SquareRate.rates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.rates

/--
info: 'LeanCH.DirectCapstone.SquareRate.prices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.prices

/--
info: 'LeanCH.DirectCapstone.SquareRate.Prices.cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Prices.cap

/--
info: 'LeanCH.DirectCapstone.SquareRate.reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.reciprocal

/--
info: 'LeanCH.DirectCapstone.SquareRate.split_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.split_rows

/--
info: 'LeanCH.DirectCapstone.SquareRate.Prices.total_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Prices.total_cost

/--
info: 'LeanCH.DirectCapstone.SquareRate.Route.sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Route.sum_le

/--
info: 'LeanCH.DirectCapstone.SquareRate.Route.root_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Route.root_sum

/--
info: 'LeanCH.DirectCapstone.SquareRate.Prices.error_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Prices.error_bound

/--
info: 'LeanCH.DirectCapstone.SquareRate.Route.error_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Route.error_bound

/--
info: 'LeanCH.DirectCapstone.SquareRate.error_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.error_zero

/--
info: 'LeanCH.DirectCapstone.SquareRate.Route.exact_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Route.exact_bound

/--
info: 'LeanCH.DirectCapstone.SquareRate.flip_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.flip_mem

/--
info: 'LeanCH.DirectCapstone.SquareRate.flip_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.flip_mass

/--
info: 'LeanCH.DirectCapstone.SquareRate.left_turned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.left_turned

/--
info: 'LeanCH.DirectCapstone.SquareRate.right_turned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.right_turned

/--
info: 'LeanCH.DirectCapstone.SquareRate.Opposes.route' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Opposes.route

/--
info: 'LeanCH.DirectCapstone.SquareRate.Opposes.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Opposes.bound

/--
info: 'LeanCH.DirectCapstone.SquareRate.Opposes.paired' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Opposes.paired

/--
info: 'LeanCH.DirectCapstone.SquareRate.band_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.band_mem

/--
info: 'LeanCH.DirectCapstone.SquareRate.positions_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.positions_mem

/--
info: 'LeanCH.DirectCapstone.SquareRate.positions_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.positions_card

/--
info: 'LeanCH.DirectCapstone.SquareRate.in_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.in_band

/--
info: 'LeanCH.DirectCapstone.SquareRate.band_corners' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.band_corners

/--
info: 'LeanCH.DirectCapstone.SquareRate.bands_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.bands_disjoint

/--
info: 'LeanCH.DirectCapstone.SquareRate.bands_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.bands_mass

/--
info: 'LeanCH.DirectCapstone.SquareRate.Plan.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Plan.bound

/--
info: 'LeanCH.DirectCapstone.SquareRate.Plan.same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Plan.same

/--
info: 'LeanCH.DirectCapstone.SquareRate.Plan.unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Plan.unit

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_cycle_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_cycle_transport

/--
info: 'LeanCH.DirectCapstone.SquareRate.weights_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.weights_positive

/--
info: 'LeanCH.DirectCapstone.SquareRate.weights_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.weights_total

/--
info: 'LeanCH.DirectCapstone.SquareRate.cross_arrows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.cross_arrows

/--
info: 'LeanCH.DirectCapstone.SquareRate.inverse_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.inverse_identity

/--
info: 'LeanCH.DirectCapstone.SquareRate.inverse_errors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.inverse_errors

/--
info: 'LeanCH.DirectCapstone.SquareRate.InverseTest.close' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.InverseTest.close

/--
info: 'LeanCH.DirectCapstone.SquareRate.square_errors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.square_errors

/--
info: 'LeanCH.DirectCapstone.SquareRate.square_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.square_unit

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_inverse_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_inverse_transport

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_square_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_square_error

/--
info: 'LeanCH.DirectCapstone.SquareRate.Covers.compare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Covers.compare

/--
info: 'LeanCH.DirectCapstone.SquareRate.cover_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.cover_bound

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pays.of_covers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pays.of_covers

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pays.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pays.split

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pays.of_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pays.of_block

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pays.of_allocations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pays.of_allocations

/--
info: 'LeanCH.DirectCapstone.SquareRate.Earns.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Earns.bound

/--
info: 'LeanCH.DirectCapstone.SquareRate.earnings_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.earnings_bound

/--
info: 'LeanCH.DirectCapstone.SquareRate.inverse_affinity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.inverse_affinity

/--
info: 'LeanCH.DirectCapstone.SquareRate.ArcExpansion.unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.ArcExpansion.unit

/--
info: 'LeanCH.DirectCapstone.SquareRate.ArcExpansion.reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.ArcExpansion.reverse

/--
info: 'LeanCH.DirectCapstone.SquareRate.ArcExpansion.density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.ArcExpansion.density

/--
info: 'LeanCH.DirectCapstone.SquareRate.ArcExpansion.order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.ArcExpansion.order

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_affinity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_affinity

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_arc_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_arc_expansion

/--
info: 'LeanCH.DirectCapstone.SquareRate.sum_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.sum_identity

/--
info: 'LeanCH.DirectCapstone.SquareRate.uniform_earnings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.uniform_earnings

/--
info: 'LeanCH.DirectCapstone.SquareRate.sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.sum_bound

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_either_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_either_test

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_sum_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_sum_test

/--
info: 'LeanCH.DirectCapstone.SquareRate.Supported.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Supported.nonneg

/--
info: 'LeanCH.DirectCapstone.SquareRate.Supported.walk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Supported.walk

/--
info: 'LeanCH.DirectCapstone.SquareRate.Supported.row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Supported.row

/--
info: 'LeanCH.DirectCapstone.SquareRate.Supported.reverse_mark' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Supported.reverse_mark

/--
info: 'LeanCH.DirectCapstone.SquareRate.Supported.expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Supported.expansion

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_return_spread' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_return_spread

/--
info: 'LeanCH.DirectCapstone.SquareRate.bottleneck_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.bottleneck_exists

/--
info: 'LeanCH.DirectCapstone.SquareRate.Bottleneck.floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Bottleneck.floor

/--
info: 'LeanCH.DirectCapstone.SquareRate.Bottleneck.local_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Bottleneck.local_cover

/--
info: 'LeanCH.DirectCapstone.SquareRate.Bottleneck.residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Bottleneck.residual

/--
info: 'LeanCH.DirectCapstone.SquareRate.score_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.score_exists

/--
info: 'LeanCH.DirectCapstone.SquareRate.Score.pays' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Score.pays

/--
info: 'LeanCH.DirectCapstone.SquareRate.Score.attained' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Score.attained

/--
info: 'LeanCH.DirectCapstone.SquareRate.Score.exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Score.exact

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pays.loss_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pays.loss_cut

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pays.cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pays.cap

/--
info: 'LeanCH.DirectCapstone.SquareRate.Earns.square_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Earns.square_cut

/--
info: 'LeanCH.DirectCapstone.SquareRate.Improves.extend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Improves.extend

/--
info: 'LeanCH.DirectCapstone.SquareRate.Improves.cheaper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Improves.cheaper

/--
info: 'LeanCH.DirectCapstone.SquareRate.stable_of_not_CH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.stable_of_not_CH

/--
info: 'LeanCH.DirectCapstone.SquareRate.optimal_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.optimal_exists

/--
info: 'LeanCH.DirectCapstone.SquareRate.Optimal.best' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Optimal.best

/--
info: 'LeanCH.DirectCapstone.SquareRate.optimal_misses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.optimal_misses

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_reversal_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_reversal_test

/--
info: 'LeanCH.DirectCapstone.SquareRate.Move.zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Move.zero

/--
info: 'LeanCH.DirectCapstone.SquareRate.Move.slack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Move.slack

/--
info: 'LeanCH.DirectCapstone.SquareRate.Move.improves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Move.improves

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_three_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_three_columns

/--
info: 'LeanCH.DirectCapstone.SquareRate.endpoint_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.endpoint_bound

/--
info: 'LeanCH.DirectCapstone.SquareRate.endpoint_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.endpoint_total

/--
info: 'LeanCH.DirectCapstone.SquareRate.endpoint_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.endpoint_slack

/--
info: 'LeanCH.DirectCapstone.SquareRate.endpoint_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.endpoint_row

/--
info: 'LeanCH.DirectCapstone.SquareRate.variance_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.variance_identity

/--
info: 'LeanCH.DirectCapstone.SquareRate.allowance_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.allowance_pos

/--
info: 'LeanCH.DirectCapstone.SquareRate.VariancePass.row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.VariancePass.row

/--
info: 'LeanCH.DirectCapstone.SquareRate.VariancePass.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.VariancePass.excludes

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_endpoint_variance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_endpoint_variance

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.lost_heads' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.lost_heads

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.split_heads' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.split_heads

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.prime

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.unequal_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.unequal_three

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.contact_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.contact_gap

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_separated_variance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_separated_variance

/--
info: 'LeanCH.DirectCapstone.SquareRate.endpoint_slack_of_bands' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.endpoint_slack_of_bands

/--
info: 'LeanCH.DirectCapstone.SquareRate.first_band_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.first_band_cut

/--
info: 'LeanCH.DirectCapstone.SquareRate.price_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.price_floor

/--
info: 'LeanCH.DirectCapstone.SquareRate.BudgetFlow.payment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.BudgetFlow.payment

/--
info: 'LeanCH.DirectCapstone.SquareRate.BudgetFlow.band_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.BudgetFlow.band_bound

/--
info: 'LeanCH.DirectCapstone.SquareRate.BudgetFlow.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.BudgetFlow.excludes

/--
info: 'LeanCH.DirectCapstone.SquareRate.FlowPass.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.FlowPass.excludes

/--
info: 'LeanCH.DirectCapstone.SquareRate.FlowPass.excludes_reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.FlowPass.excludes_reverse

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_budget_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_budget_flow

/--
info: 'LeanCH.DirectCapstone.SquareRate.quote_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.quote_exists

/--
info: 'LeanCH.DirectCapstone.SquareRate.Quote.swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Quote.swap

/--
info: 'LeanCH.DirectCapstone.SquareRate.Quote.reweight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Quote.reweight

/--
info: 'LeanCH.DirectCapstone.SquareRate.Quote.equal_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Quote.equal_cost

/--
info: 'LeanCH.DirectCapstone.SquareRate.Quote.unique_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Quote.unique_left

/--
info: 'LeanCH.DirectCapstone.SquareRate.Quote.antitone_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Quote.antitone_left

/--
info: 'LeanCH.DirectCapstone.SquareRate.priced_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.priced_exists

/--
info: 'LeanCH.DirectCapstone.SquareRate.Priced.swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Priced.swap

/--
info: 'LeanCH.DirectCapstone.SquareRate.Priced.raise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Priced.raise

/--
info: 'LeanCH.DirectCapstone.SquareRate.revise_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.revise_identity

/--
info: 'LeanCH.DirectCapstone.SquareRate.Priced.improve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Priced.improve

/--
info: 'LeanCH.DirectCapstone.SquareRate.Priced.progress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Priced.progress

/--
info: 'LeanCH.DirectCapstone.SquareRate.Priced.row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Priced.row

/--
info: 'LeanCH.DirectCapstone.SquareRate.Step.earns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Step.earns

/--
info: 'LeanCH.DirectCapstone.SquareRate.Step.contracts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Step.contracts

/--
info: 'LeanCH.DirectCapstone.SquareRate.Orbit.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Orbit.total

/--
info: 'LeanCH.DirectCapstone.SquareRate.Orbit.decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Orbit.decay

/--
info: 'LeanCH.DirectCapstone.SquareRate.Updated.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Updated.upper

/--
info: 'LeanCH.DirectCapstone.SquareRate.Step.log_convex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Step.log_convex

/--
info: 'LeanCH.DirectCapstone.SquareRate.Orbit.log_convex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Orbit.log_convex

/--
info: 'LeanCH.DirectCapstone.SquareRate.Priced.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Priced.positive

/--
info: 'LeanCH.DirectCapstone.SquareRate.orbit_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.orbit_exists

/--
info: 'LeanCH.DirectCapstone.SquareRate.Orbit.drains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Orbit.drains

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_price_iteration' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_price_iteration

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.sum_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.sum_square

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.Run.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.Run.positive

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.Run.ratio_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.Run.ratio_pos

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.Run.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.Run.upper

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.Run.log_convex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.Run.log_convex

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.Run.monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.Run.monotone

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.Run.compress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.Run.compress

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.Run.has_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.Run.has_ceiling

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.Run.ratio_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.Run.ratio_le

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.Run.total_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.Run.total_le

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.Run.bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.Run.bracket

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.Run.radius_le_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.Run.radius_le_of_bound

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.Run.limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.Run.limit

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.Pair.mid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.Pair.mid

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.closed

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.loads_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.loads_cost

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.optimal

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.start_of_live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.start_of_live

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.start

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.ceiling_of_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.ceiling_of_first

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.Run.optimal_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.Run.optimal_mix

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.mix_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.mix_lower

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.Run.maximin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.Run.maximin

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.step_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.step_le

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.alternating_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.alternating_le

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.Pair.ones' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.Pair.ones

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.ceiling_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.ceiling_exists

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.lower

/--
info: 'LeanCH.DirectCapstone.SquareRate.Joint.strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Joint.strict

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_joint_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_joint_radius

/--
info: 'LeanCH.DirectCapstone.SquareRate.Repeat.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Repeat.split

/--
info: 'LeanCH.DirectCapstone.SquareRate.Repeat.pays' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Repeat.pays

/--
info: 'LeanCH.DirectCapstone.SquareRate.Repeat.charge_copy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Repeat.charge_copy

/--
info: 'LeanCH.DirectCapstone.SquareRate.Repeat.radius_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Repeat.radius_bound

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.bound

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.Pays.band_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.Pays.band_le

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.Paid.density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.Paid.density

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.EitherWay.small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.EitherWay.small

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.exclude' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.exclude

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_cross_cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_cross_cuts

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.small_of_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.small_of_density

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.best_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.best_exists

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.Best.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.Best.total

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.Best.restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.Best.restrict

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.compare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.compare

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.overlap

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.disjoint_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.disjoint_bound

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.Split.small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.Split.small

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.exclude_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.exclude_split

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.Best.discount' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.Best.discount

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.Best.priced_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.Best.priced_total

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.priced_compare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.priced_compare

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.discount_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.discount_bound

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.first_discount' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.first_discount

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.cover_of_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.cover_of_upper

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.Cover.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.Cover.lower

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.cover_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.cover_iff

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.cover_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.cover_budget

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.Covered.density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.Covered.density

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.exclude_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.exclude_cover

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.last_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.last_cover

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.first_last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.first_last

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.three_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.three_gap

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.exclude_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.exclude_three

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.exclude_dominant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.exclude_dominant

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_cross_covers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_cross_covers

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.strict_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.strict_exterior

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.terminal_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.terminal_bound

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.strict_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.strict_band

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.cancellation

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.pivot_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.pivot_sum

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.exclude_separated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.exclude_separated

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.terminal_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.terminal_gap

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.exclude_terminal_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.exclude_terminal_total

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.cheap_best' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.cheap_best

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.price_terminal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.price_terminal

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.terminal_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.terminal_floor

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.CutPrices.links' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.CutPrices.links

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.CutPrices.bills' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.CutPrices.bills

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.witness

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.CutPrices.shared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.CutPrices.shared

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.CutPrices.terminal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.CutPrices.terminal

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.CollisionThrough.restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.CollisionThrough.restrict

/--
info: 'LeanCH.DirectCapstone.SquareRate.Rates.dominated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Rates.dominated

/--
info: 'LeanCH.DirectCapstone.SquareRate.Rates.suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Rates.suffix

/--
info: 'LeanCH.DirectCapstone.SquareRate.cost_submodular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.cost_submodular

/--
info: 'LeanCH.DirectCapstone.SquareRate.Prices.threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Prices.threshold

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_cut_prices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_cut_prices

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_dual_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_dual_collision

/--
info: 'LeanCH.DirectCapstone.SquareRate.Twenty.free' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Twenty.free

/--
info: 'LeanCH.DirectCapstone.SquareRate.Twenty.complete' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Twenty.complete

/--
info: 'LeanCH.DirectCapstone.SquareRate.Twenty.bills' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Twenty.bills

/--
info: 'LeanCH.DirectCapstone.SquareRate.Twenty.squares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Twenty.squares

/--
info: 'LeanCH.DirectCapstone.SquareRate.Twenty.cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Twenty.cuts

/--
info: 'LeanCH.DirectCapstone.SquareRate.Twenty.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Twenty.positive

/--
info: 'LeanCH.DirectCapstone.SquareRate.Twenty.equal_load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Twenty.equal_load

/--
info: 'LeanCH.DirectCapstone.SquareRate.Twenty.live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Twenty.live

/--
info: 'LeanCH.DirectCapstone.SquareRate.Twenty.strict_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Twenty.strict_first

/--
info: 'LeanCH.DirectCapstone.SquareRate.Twenty.first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Twenty.first

/--
info: 'LeanCH.DirectCapstone.SquareRate.Twenty.under' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Twenty.under

/--
info: 'LeanCH.DirectCapstone.SquareRate.Twenty.linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Twenty.linear

/--
info: 'LeanCH.DirectCapstone.SquareRate.Twenty.product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Twenty.product

/--
info: 'LeanCH.DirectCapstone.SquareRate.Twenty.not_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Twenty.not_collision

/--
info: 'LeanCH.DirectCapstone.SquareRate.Twenty.not_through' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Twenty.not_through

/--
info: 'LeanCH.DirectCapstone.SquareRate.CrossCut.rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.CrossCut.rigid

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pool.lift' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pool.lift

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pool.free' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pool.free

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pool.mem_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pool.mem_block

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pool.mem_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pool.mem_hits

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pool.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pool.total

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pool.exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pool.exterior

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pool.exclude' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pool.exclude

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pool.Pays.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pool.Pays.excludes

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pool.Pays.clash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pool.Pays.clash

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pool.strict_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pool.strict_rectangle

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pool.rectangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pool.rectangle

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pool.reserve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pool.reserve

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pool.hall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pool.hall

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pool.column_hall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pool.column_hall

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pool.weak_exclude' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pool.weak_exclude

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pool.distribution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pool.distribution

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pool.deletion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pool.deletion

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pool.quantitative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pool.quantitative

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pool.terminal_reserve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pool.terminal_reserve

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pool.Repair.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pool.Repair.excludes

/--
info: 'LeanCH.DirectCapstone.SquareRate.Pool.RepairThrough.restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Pool.RepairThrough.restrict

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_pool' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_pool

/--
info: 'LeanCH.DirectCapstone.SquareRate.Eleven.free' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Eleven.free

/--
info: 'LeanCH.DirectCapstone.SquareRate.Eleven.complete' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Eleven.complete

/--
info: 'LeanCH.DirectCapstone.SquareRate.Eleven.prices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Eleven.prices

/--
info: 'LeanCH.DirectCapstone.SquareRate.Eleven.reversal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Eleven.reversal

/--
info: 'LeanCH.DirectCapstone.SquareRate.Eleven.two_arc_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Eleven.two_arc_cut

/--
info: 'LeanCH.DirectCapstone.SquareRate.Eleven.difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Eleven.difference

/--
info: 'LeanCH.DirectCapstone.SquareRate.Eleven.real_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Eleven.real_difference

/--
info: 'LeanCH.DirectCapstone.SquareRate.Eleven.all_mixes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareRate.Eleven.all_mixes

/--
info: 'LeanCH.DirectCapstone.RankPath.grid_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.grid_mem

/--
info: 'LeanCH.DirectCapstone.RankPath.high_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.high_mem

/--
info: 'LeanCH.DirectCapstone.RankPath.low_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.low_mem

/--
info: 'LeanCH.DirectCapstone.RankPath.high_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.high_total

/--
info: 'LeanCH.DirectCapstone.RankPath.low_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.low_total

/--
info: 'LeanCH.DirectCapstone.RankPath.high_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.high_round

/--
info: 'LeanCH.DirectCapstone.RankPath.low_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.low_round

/--
info: 'LeanCH.DirectCapstone.RankPath.Crossing.high_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.Crossing.high_count

/--
info: 'LeanCH.DirectCapstone.RankPath.Crossing.low_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.Crossing.low_count

/--
info: 'LeanCH.DirectCapstone.RankPath.Crossing.plus_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.Crossing.plus_bound

/--
info: 'LeanCH.DirectCapstone.RankPath.Crossing.minus_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.Crossing.minus_bound

/--
info: 'LeanCH.DirectCapstone.RankPath.area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.area

/--
info: 'LeanCH.DirectCapstone.RankPath.grid_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.grid_count

/--
info: 'LeanCH.DirectCapstone.RankPath.balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.balance

/--
info: 'LeanCH.DirectCapstone.RankPath.Crossing.score' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.Crossing.score

/--
info: 'LeanCH.DirectCapstone.RankPath.miss_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.miss_cap

/--
info: 'LeanCH.DirectCapstone.RankPath.incoming_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.incoming_cap

/--
info: 'LeanCH.DirectCapstone.RankPath.totals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.totals

/--
info: 'LeanCH.DirectCapstone.RankPath.exit_below' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.exit_below

/--
info: 'LeanCH.DirectCapstone.RankPath.crossing_of_no_return' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.crossing_of_no_return

/--
info: 'LeanCH.DirectCapstone.RankPath.profile_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.profile_bound

/--
info: 'LeanCH.DirectCapstone.RankPath.closed_walk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.closed_walk

/--
info: 'LeanCH.DirectCapstone.RankPath.split_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.split_range

/--
info: 'LeanCH.DirectCapstone.RankPath.quo' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.quo

/--
info: 'LeanCH.DirectCapstone.RankPath.repeat_miss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.repeat_miss

/--
info: 'LeanCH.DirectCapstone.RankPath.Ceiling.repeat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.Ceiling.repeat

/--
info: 'LeanCH.DirectCapstone.RankPath.above_repeat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.above_repeat

/--
info: 'LeanCH.DirectCapstone.RankPath.below_repeat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.below_repeat

/--
info: 'LeanCH.DirectCapstone.RankPath.plus_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.plus_scaled

/--
info: 'LeanCH.DirectCapstone.RankPath.minus_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.minus_scaled

/--
info: 'LeanCH.DirectCapstone.RankPath.midpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.midpoint

/--
info: 'LeanCH.DirectCapstone.RankPath.midpoint_walk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.midpoint_walk

/--
info: 'LeanCH.DirectCapstone.RankPath.odd_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.odd_sum

/--
info: 'LeanCH.DirectCapstone.RankPath.above_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.above_block

/--
info: 'LeanCH.DirectCapstone.RankPath.below_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.below_block

/--
info: 'LeanCH.DirectCapstone.RankPath.Blocks.envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.Blocks.envelope

/--
info: 'LeanCH.DirectCapstone.RankPath.miss_le_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.miss_le_outside

/--
info: 'LeanCH.DirectCapstone.RankPath.outside_walk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.outside_walk

/--
info: 'LeanCH.DirectCapstone.RankPath.block_walk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankPath.block_walk

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_rank_area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_rank_area

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_rank_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_rank_blocks

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.Feasible.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.Feasible.total

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.Feasible.cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.Feasible.cap

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.minimum

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.optimal_direction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.optimal_direction

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.on_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.on_rows

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.linked_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.linked_sym

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.linked_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.linked_subset

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.row_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.row_cost

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.linked_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.linked_bound

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.gap_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.gap_bound

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.polynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.polynomial

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.count

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_weighted_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_weighted_gaps

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_few_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_few_gaps

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.child_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.child_row

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.gap_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.gap_symm

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.sum_chargeAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.sum_chargeAt

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.self_chargeAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.self_chargeAt

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.flip_chargeAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.flip_chargeAt

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.dual_at_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.dual_at_minimum

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.rev_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.rev_gaps

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.Dual.combined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.Dual.combined

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.Dual.reverse_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.Dual.reverse_subset

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.Dual.reverse_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.Dual.reverse_cover

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.pair_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.pair_square

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.Dual.total_reversed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.Dual.total_reversed

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.Dual.gap_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.Dual.gap_identity

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.Dual.reverse_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.Dual.reverse_bound

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.forward_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.forward_bound

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.clears.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.clears.mono

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.Dual.clears_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.Dual.clears_price

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.clears.numeric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.clears.numeric

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.induced_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.induced_price

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.restrict_or_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.restrict_or_positive

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.price_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.price_nonneg

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.unit_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.unit_cost

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.density

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.weighted_missing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.weighted_missing

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.missing_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.missing_count

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.density_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.density_order

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_dense_arcs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_dense_arcs

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.sum_rows_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.sum_rows_cross

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.multipliers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.multipliers

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.induced_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.induced_linked

/--
info: 'LeanCH.DirectCapstone.PathPrune.Cost.restrict_or_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Cost.restrict_or_linked

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.beta_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.beta_pos

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.beta_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.beta_lt

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.beta_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.beta_cubic

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.c_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.c_pos

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.factor_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.factor_pos

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.subset_surplus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.subset_surplus

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.image_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.image_le

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.wn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.wn

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.upper

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.hnonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.hnonneg

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.child' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.child

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.active_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.active_cost

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.contact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.contact

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.parent

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.exit_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.exit_bound

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.theta_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.theta_pos

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.retain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.retain

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.reserve_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.reserve_nn

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.parent_variation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.parent_variation

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.average_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.average_gap

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.step_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.step_pos

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.linked_targets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.linked_targets

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.linked_corners' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.linked_corners

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.spare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.spare

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.cover

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.priced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.priced

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.incoming_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.incoming_total

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.incoming_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.incoming_self

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.linked_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.linked_total

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.linked_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.linked_self

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.linked_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.linked_flip

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.price_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.price_bound

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.small_arcs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.small_arcs

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.large_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.large_mass

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.weighted_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.weighted_moment

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.part_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.part_nn

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.part_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.part_le

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.times_part' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.times_part

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.row_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.row_gain

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.incompatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.incompatible

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.multiplier_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.multiplier_nn

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.parent_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.parent_upper

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.incoming_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.incoming_upper

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.lower_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.lower_row

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.lower_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.lower_sum

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.Frame.contradiction

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.unit_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.unit_linked

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.weighted_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.weighted_linked

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.linked_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.linked_count

/--
info: 'LeanCH.DirectCapstone.PathPrune.Adaptive.dense_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Adaptive.dense_order

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_linked_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_linked_weight

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_linked_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_linked_count

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_arc_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_arc_count

/--
info: 'LeanCH.DirectCapstone.Reciprocal.unweighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Reciprocal.unweighted

/--
info: 'LeanCH.DirectCapstone.Reciprocal.of_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Reciprocal.of_nat

/--
info: 'LeanCH.DirectCapstone.Reciprocal.weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Reciprocal.weighted

/--
info: 'LeanCH.DirectCapstone.Reciprocal.weightedSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Reciprocal.weightedSet

/--
info: 'LeanCH.DirectCapstone.Reciprocal.smallRow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Reciprocal.smallRow

/--
info: 'LeanCH.DirectCapstone.ShortCycle.shortcut_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.shortcut_free

/--
info: 'LeanCH.DirectCapstone.ShortCycle.sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.sum_le

/--
info: 'LeanCH.DirectCapstone.ShortCycle.exits_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.exits_avoid

/--
info: 'LeanCH.DirectCapstone.ShortCycle.shortcut_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.shortcut_floor

/--
info: 'LeanCH.DirectCapstone.ShortCycle.tail_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.tail_price

/--
info: 'LeanCH.DirectCapstone.ShortCycle.loss_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.loss_nn

/--
info: 'LeanCH.DirectCapstone.ShortCycle.loss_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.loss_le

/--
info: 'LeanCH.DirectCapstone.ShortCycle.loss_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.loss_floor

/--
info: 'LeanCH.DirectCapstone.ShortCycle.mem_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.mem_ball

/--
info: 'LeanCH.DirectCapstone.ShortCycle.loss_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.loss_two

/--
info: 'LeanCH.DirectCapstone.ShortCycle.mem_column' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.mem_column

/--
info: 'LeanCH.DirectCapstone.ShortCycle.transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.transpose

/--
info: 'LeanCH.DirectCapstone.ShortCycle.priced_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.priced_le

/--
info: 'LeanCH.DirectCapstone.ShortCycle.mean_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.mean_loss

/--
info: 'LeanCH.DirectCapstone.ShortCycle.Floors.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.Floors.positive

/--
info: 'LeanCH.DirectCapstone.ShortCycle.Floors.basic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.Floors.basic

/--
info: 'LeanCH.DirectCapstone.ShortCycle.Floors.reprice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.Floors.reprice

/--
info: 'LeanCH.DirectCapstone.ShortCycle.Floors.remove' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.Floors.remove

/--
info: 'LeanCH.DirectCapstone.ShortCycle.Floors.two_rates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.Floors.two_rates

/--
info: 'LeanCH.DirectCapstone.ShortCycle.charge_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.charge_zero

/--
info: 'LeanCH.DirectCapstone.ShortCycle.charge_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.charge_step

/--
info: 'LeanCH.DirectCapstone.ShortCycle.charge_lt_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.charge_lt_five

/--
info: 'LeanCH.DirectCapstone.ShortCycle.volume_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.volume_zero

/--
info: 'LeanCH.DirectCapstone.ShortCycle.ball_inc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.ball_inc

/--
info: 'LeanCH.DirectCapstone.ShortCycle.volume_inc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.volume_inc

/--
info: 'LeanCH.DirectCapstone.ShortCycle.first_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.first_inside

/--
info: 'LeanCH.DirectCapstone.ShortCycle.next_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.next_inside

/--
info: 'LeanCH.DirectCapstone.ShortCycle.prefix_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.prefix_floors

/--
info: 'LeanCH.DirectCapstone.ShortCycle.layer_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.layer_charge

/--
info: 'LeanCH.DirectCapstone.ShortCycle.prefix_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.prefix_charge

/--
info: 'LeanCH.DirectCapstone.ShortCycle.prefix_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.prefix_growth

/--
info: 'LeanCH.DirectCapstone.ShortCycle.ball_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.ball_budget

/--
info: 'LeanCH.DirectCapstone.ShortCycle.weighted_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.weighted_order

/--
info: 'LeanCH.DirectCapstone.ShortCycle.order_add_ten' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortCycle.order_add_ten

/--
info: 'LeanCH.DirectCapstone.girth_add_ten' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.girth_add_ten

/--
info: 'LeanCH.DirectCapstone.ArcBalls.arcSum_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcBalls.arcSum_add

/--
info: 'LeanCH.DirectCapstone.ArcBalls.arcSum_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcBalls.arcSum_const

/--
info: 'LeanCH.DirectCapstone.ArcBalls.arcSum_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcBalls.arcSum_mono

/--
info: 'LeanCH.DirectCapstone.ArcBalls.arcSum_last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcBalls.arcSum_last

/--
info: 'LeanCH.DirectCapstone.ArcBalls.count_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcBalls.count_in

/--
info: 'LeanCH.DirectCapstone.ArcBalls.size_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcBalls.size_ge

/--
info: 'LeanCH.DirectCapstone.ArcBalls.transitive_triples' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcBalls.transitive_triples

/--
info: 'LeanCH.DirectCapstone.ArcBalls.end_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcBalls.end_count

/--
info: 'LeanCH.DirectCapstone.ArcBalls.disjoint_parents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcBalls.disjoint_parents

/--
info: 'LeanCH.DirectCapstone.ArcBalls.count_arc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcBalls.count_arc

/--
info: 'LeanCH.DirectCapstone.ArcBalls.count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcBalls.count

/--
info: 'LeanCH.DirectCapstone.ArcBalls.order_of_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcBalls.order_of_growth

/--
info: 'LeanCH.DirectCapstone.ArcBalls.three_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcBalls.three_cost

/--
info: 'LeanCH.DirectCapstone.ArcBalls.localMin_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcBalls.localMin_le

/--
info: 'LeanCH.DirectCapstone.ArcBalls.choose_min' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcBalls.choose_min

/--
info: 'LeanCH.DirectCapstone.ArcBalls.pays' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcBalls.pays

/--
info: 'LeanCH.DirectCapstone.ArcBalls.three_min' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcBalls.three_min

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_arc_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_arc_growth

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_arc_boundaries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_arc_boundaries

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_common_exits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_common_exits

/--
info: 'LeanCH.DirectCapstone.SignedSlice.exists_window_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SignedSlice.exists_window_failure

/--
info: 'LeanCH.DirectCapstone.SignedSlice.exists_clipped_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SignedSlice.exists_clipped_failure

/--
info: 'LeanCH.DirectCapstone.SignedSlice.exists_proper_clipped_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SignedSlice.exists_proper_clipped_failure

/--
info: 'LeanCH.DirectCapstone.SignedSlice.nonneg_of_smaller' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SignedSlice.nonneg_of_smaller

/--
info: 'LeanCH.DirectCapstone.alignedScalar_of_frac' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.alignedScalar_of_frac

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.ratio_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.ratio_window

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.aligned_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.aligned_failure

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.not_alignedScalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.not_alignedScalar

/--
info: 'LeanCH.DirectCapstone.frac_iff_alignedScalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.frac_iff_alignedScalar

/--
info: 'LeanCH.DirectCapstone.alignedScalar_le_twice_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.alignedScalar_le_twice_add_two

/--
info: 'LeanCH.DirectCapstone.AlignedVector.expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedVector.expand

/--
info: 'LeanCH.DirectCapstone.AlignedVector.identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedVector.identity

/--
info: 'LeanCH.DirectCapstone.AlignedVector.nonneg_of_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedVector.nonneg_of_product

/--
info: 'LeanCH.DirectCapstone.AlignedVector.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedVector.endpoint

/--
info: 'LeanCH.DirectCapstone.AlignedVector.trace_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedVector.trace_lt

/--
info: 'LeanCH.DirectCapstone.AlignedVector.residual_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedVector.residual_lt

/--
info: 'LeanCH.DirectCapstone.AlignedVector.of_sink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedVector.of_sink

/--
info: 'LeanCH.DirectCapstone.AlignedVector.slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedVector.slice

/--
info: 'LeanCH.DirectCapstone.AlignedVector.source_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedVector.source_barrier

/--
info: 'LeanCH.DirectCapstone.AlignedVector.of_universal_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedVector.of_universal_source

/--
info: 'LeanCH.DirectCapstone.AlignedVector.row_projection_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedVector.row_projection_pos

/--
info: 'LeanCH.DirectCapstone.AlignedVector.source_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedVector.source_witness

/--
info: 'LeanCH.DirectCapstone.AlignedVector.scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedVector.scalar

/--
info: 'LeanCH.DirectCapstone.frac_of_alignedVector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.frac_of_alignedVector

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_alignedScalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_alignedScalar

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.vector_failure_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.vector_failure_coordinate

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.vector_of_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.vector_of_positive

/--
info: 'LeanCH.DirectCapstone.SignedSlice.exists_penalized_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SignedSlice.exists_penalized_failure

/--
info: 'LeanCH.DirectCapstone.AlignedClosed.at_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedClosed.at_total

/--
info: 'LeanCH.DirectCapstone.AlignedClosed.identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedClosed.identity

/--
info: 'LeanCH.DirectCapstone.AlignedClosed.difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedClosed.difference

/--
info: 'LeanCH.DirectCapstone.AlignedClosed.outClosed_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedClosed.outClosed_le

/--
info: 'LeanCH.DirectCapstone.AlignedClosed.aligned_outClosed_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedClosed.aligned_outClosed_le

/--
info: 'LeanCH.DirectCapstone.AlignedClosed.of_large_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedClosed.of_large_row

/--
info: 'LeanCH.DirectCapstone.AlignedClosed.of_sink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedClosed.of_sink

/--
info: 'LeanCH.DirectCapstone.AlignedClosed.strong_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedClosed.strong_failure

/--
info: 'LeanCH.DirectCapstone.AlignedClosed.Scalar.aligned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedClosed.Scalar.aligned

/--
info: 'LeanCH.DirectCapstone.AlignedClosed.scalar_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedClosed.scalar_unit

/--
info: 'LeanCH.DirectCapstone.AlignedClosed.scalar_of_frac' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedClosed.scalar_of_frac

/--
info: 'LeanCH.DirectCapstone.AlignedClosed.scalar_of_terminal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.AlignedClosed.scalar_of_terminal

/--
info: 'LeanCH.DirectCapstone.frac_iff_strong_corrected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.frac_iff_strong_corrected

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.mass_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.mass_identity

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.compare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.compare

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.missing_sum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.missing_sum_nonneg

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.corrected_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.corrected_nonneg

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.terminal_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.terminal_failure

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.clip_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.clip_le

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.flip

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.scale

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.scalar_of_clipped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.scalar_of_clipped

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_nonedge_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_nonedge_energy

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.complement_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.complement_identity

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.value_of_fractional_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.value_of_fractional_cover

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.value_of_complement_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.value_of_complement_cover

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.tight_oriented' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.tight_oriented

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.tight_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.tight_cover

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.value_tightCirculant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.value_tightCirculant

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.interval_pack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.interval_pack

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.missing_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.missing_eq

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.bound_of_two_estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.bound_of_two_estimates

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.pairBound_of_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.pairBound_of_packing

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.pairBound_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.pairBound_interval

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.balance_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.balance_rows

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.pairBound_iff_clipped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.pairBound_iff_clipped

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.clipped_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.clipped_interval

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.subst_missing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.subst_missing

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.value_subst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.value_subst

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.clipped_subst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.clipped_subst

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.PairBound.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.PairBound.mono

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.PairBound.clipped_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.PairBound.clipped_nonneg

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.PairBound.subst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.PairBound.subst

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_pairBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_pairBound

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.vector_of_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.vector_of_packing

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.vector_intervalCirculant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.vector_intervalCirculant

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Blocks.weighted_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Blocks.weighted_block

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Blocks.tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Blocks.tangent

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Blocks.opposite_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Blocks.opposite_blocks

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Blocks.decompose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Blocks.decompose

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Blocks.charge_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Blocks.charge_nonneg

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Blocks.independent_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Blocks.independent_gram

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Blocks.cost_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Blocks.cost_le

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.vector_bipartite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.vector_bipartite

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Squares.of_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Squares.of_coeff

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Squares.mantel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Squares.mantel

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Squares.capped_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Squares.capped_law

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Squares.route_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Squares.route_coeff

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Squares.of_route' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Squares.of_route

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Squares.edge_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Squares.edge_balance

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.vector_triangle_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.vector_triangle_free

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.VectorBound.corrected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.VectorBound.corrected

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.VectorBound.aligned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.VectorBound.aligned

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.VectorBound.slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.VectorBound.slice

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.VectorBound.subst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.VectorBound.subst

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.VectorBound.triangle_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.VectorBound.triangle_free

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.VectorBound.interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.VectorBound.interval

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.slice_triangle_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.slice_triangle_free

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.slice_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.slice_interval

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Direction.monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Direction.monotone

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Direction.reduce' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Direction.reduce

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Direction.eliminate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Direction.eliminate

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.restrict_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.restrict_le

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.safe_of_sink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.safe_of_sink

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Direction.of_deletions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Direction.of_deletions

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.safe_of_directions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.safe_of_directions

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_energy_directions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_energy_directions

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.safe_three_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.safe_three_int

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Ten.safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Ten.safe

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Ten.corrected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Ten.corrected

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Secant.identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Secant.identity

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Secant.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Secant.symm

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Secant.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Secant.mono

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Secant.nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Secant.nn

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Secant.reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Secant.reflect

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Secant.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Secant.lower

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Secant.excess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Secant.excess

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Shortfalls.order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Shortfalls.order

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.motion_of_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.motion_of_order

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Direction.motion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Direction.motion

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Motion.monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Motion.monotone

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Motion.reduce' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Motion.reduce

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Motion.eliminate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Motion.eliminate

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.no_direction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.no_direction

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Motion.of_deletions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Motion.of_deletions

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.safe_of_motions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.safe_of_motions

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_energy_motions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_energy_motions

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.safe_three_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.safe_three_transfer

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Faces.via' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Faces.via

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Faces.last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Faces.last

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Eleven.free' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Eleven.free

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Eleven.maximal' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Eleven.maximal

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Eleven.strong' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Eleven.strong

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Eleven.prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Eleven.prime

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Eleven.no_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Eleven.no_plain

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Eleven.safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Eleven.safe

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Eleven.corrected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Eleven.corrected

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.Partitions.exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.Partitions.exterior

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.VectorBound.partition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.VectorBound.partition

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.VectorBound.of_representatives' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.VectorBound.of_representatives

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Pressure.closedMissing_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Pressure.closedMissing_add

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Pressure.Dual.forward_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Pressure.Dual.forward_cut

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Pressure.Dual.reverse_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Pressure.Dual.reverse_budget

/--
info: 'LeanCH.DirectCapstone.UnitLoads.Pressure.Dual.reverse_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.Pressure.Dual.reverse_cut

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.positive_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.positive_test

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftMinimal.common_cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftMinimal.common_cuts

/--
info: 'LeanCH.DirectCapstone.NonedgeSPN.free' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeSPN.free

/--
info: 'LeanCH.DirectCapstone.NonedgeSPN.maximal' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeSPN.maximal

/--
info: 'LeanCH.DirectCapstone.NonedgeSPN.strong' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeSPN.strong

/--
info: 'LeanCH.DirectCapstone.NonedgeSPN.prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeSPN.prime

/--
info: 'LeanCH.DirectCapstone.NonedgeSPN.separation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeSPN.separation

/--
info: 'LeanCH.DirectCapstone.NonedgeSPN.no_nonedge_only' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeSPN.no_nonedge_only

/--
info: 'LeanCH.DirectCapstone.NonedgeSPN.necessary_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeSPN.necessary_budget

/--
info: 'LeanCH.DirectCapstone.NonedgeSPN.repair_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeSPN.repair_exists

/--
info: 'LeanCH.DirectCapstone.UnitCap.cut_capped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitCap.cut_capped

/--
info: 'LeanCH.DirectCapstone.UnitCap.reduce_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitCap.reduce_signed

/--
info: 'LeanCH.DirectCapstone.UnitCap.BoxTests.cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitCap.BoxTests.cuts

/--
info: 'LeanCH.DirectCapstone.UnitCap.CutTests.rankOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitCap.CutTests.rankOne

/--
info: 'LeanCH.DirectCapstone.UnitCap.RankOneTests.box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitCap.RankOneTests.box

/--
info: 'LeanCH.DirectCapstone.UnitCap.cut_iff_rankOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitCap.cut_iff_rankOne

/--
info: 'LeanCH.DirectCapstone.UnitCap.box_iff_rankOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitCap.box_iff_rankOne

/--
info: 'LeanCH.DirectCapstone.UnitCap.frac_iff_rankOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitCap.frac_iff_rankOne

/--
info: 'LeanCH.DirectCapstone.UnitCap.cuts_le_twice_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitCap.cuts_le_twice_add_two

/--
info: 'LeanCH.DirectCapstone.UnitCap.frac_iff_positive_binary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitCap.frac_iff_positive_binary

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.order_of_at_most_one_low_indegree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.order_of_at_most_one_low_indegree

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.subset_deletion_direction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.subset_deletion_direction

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.distinct_weighted_reverse_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.distinct_weighted_reverse_witnesses

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.exists_two_low_indegree_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.exists_two_low_indegree_q3

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.left_kernel_of_nonneg_load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.left_kernel_of_nonneg_load

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.exists_exterior_column' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.exists_exterior_column

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.kernel_not_proportional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.kernel_not_proportional

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.constant_of_functional_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.constant_of_functional_support

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.fork_of_nonneg_load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.fork_of_nonneg_load

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.high_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.high_nonempty

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.strict_or_low_fork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.strict_or_low_fork

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.order_of_functional_low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.order_of_functional_low

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.five_of_predecessors_and_fork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.five_of_predecessors_and_fork

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.zero_load_predecessors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.zero_load_predecessors

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.near_regular_structure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.near_regular_structure

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.kernel_support_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.kernel_support_connected

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.kernel_all_parents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.kernel_all_parents

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.two_parents_across_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.two_parents_across_cut

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.kernel_no_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.kernel_no_half

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.no_unique_exception_at_head' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.no_unique_exception_at_head

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.order_of_common_successor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.order_of_common_successor

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.two_le_card_low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.two_le_card_low

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.extend_from_low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.extend_from_low

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.total_deficit_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.total_deficit_bound

/--
info: 'LeanCH.DirectCapstone.SeymourDeletion.four_le_total_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourDeletion.four_le_total_deficit

/--
info: 'LeanCH.DirectCapstone.isQFree_of_walk_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.isQFree_of_walk_projection

/--
info: 'LeanCH.DirectCapstone.short_cycle_of_walk_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.short_cycle_of_walk_projection

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_total_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_total_deficit

/--
info: 'LeanCH.DirectCapstone.isQFree_reaches' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.isQFree_reaches

/--
info: 'LeanCH.DirectCapstone.ball_deficit_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ball_deficit_bound

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.incoming_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.incoming_cut

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.extend_low_set' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.extend_low_set

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.two_parent_induction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.two_parent_induction

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.deficit_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.deficit_q3

/--
info: 'LeanCH.DirectCapstone.CH3SmallR.ch3_of_le_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3SmallR.ch3_of_le_eight

/--
info: 'LeanCH.DirectCapstone.CH3SmallR.universal_Z0_arc_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3SmallR.universal_Z0_arc_bound

/--
info: 'LeanCH.DirectCapstone.LeastLiteralCHCounterexample.r_ge_nine_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LeastLiteralCHCounterexample.r_ge_nine_q3

/--
info: 'LeanCH.DirectCapstone.GoldenDual.normUsqShiftPos_iff_exists_simplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.GoldenDual.normUsqShiftPos_iff_exists_simplex

/--
info: 'LeanCH.DirectCapstone.GoldenDual.lorentz_sos_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.GoldenDual.lorentz_sos_collapse

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.oneVertexDeletion_exact_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.oneVertexDeletion_exact_identity

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.inv_q0_sq_sub_inv_q_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.inv_q0_sq_sub_inv_q_sq_le

/--
info: 'LeanCH.DirectCapstone.UniformDeletion.exists_delete_phi3_neg_of_outReg_3r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UniformDeletion.exists_delete_phi3_neg_of_outReg_3r

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.rev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.rev

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.fractionalVertexMerge_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.fractionalVertexMerge_ineq

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.pairMerge_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.pairMerge_ineq

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.not_inN_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.not_inN_subset

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.not_outN_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.not_outN_subset

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.exists_chordless_q_add_one_cycle_of_arc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.exists_chordless_q_add_one_cycle_of_arc

/--
info: 'LeanCH.DirectCapstone.mSubMatFormR_eq_centered_B' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mSubMatFormR_eq_centered_B

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.quad_arc_identities' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.quad_arc_identities

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.turan_strict_or_selfDual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.turan_strict_or_selfDual

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.strict_asymmetry_and_conjE_violation_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.strict_asymmetry_and_conjE_violation_q3

/--
info: 'LeanCH.DirectCapstone.OneNegSPN.two_rank1_trace_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OneNegSPN.two_rank1_trace_lower_bound

/--
info: 'LeanCH.DirectCapstone.OneNegSPN.two_cone_dnn_key_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OneNegSPN.two_cone_dnn_key_ineq

/--
info: 'LeanCH.DirectCapstone.OneNegSPN.oneNegEig_copos_gram_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OneNegSPN.oneNegEig_copos_gram_nonneg

/--
info: 'LeanCH.DirectCapstone.OneNegSPN.skew_centered_gram_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OneNegSPN.skew_centered_gram_nonneg

/--
info: 'LeanCH.DirectCapstone.OneNegSPN.vectorNormUsqShift_q2_tournament' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OneNegSPN.vectorNormUsqShift_q2_tournament

/--
info: 'LeanCH.DirectCapstone.EllipsoidSpectral.ellipsoid_harmonic_spectrum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.EllipsoidSpectral.ellipsoid_harmonic_spectrum_bound

/--
info: 'LeanCH.DirectCapstone.EllipsoidSpectral.ellipsoid_hmam_trace_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.EllipsoidSpectral.ellipsoid_hmam_trace_bound

/--
info: 'LeanCH.DirectCapstone.EllipsoidSpectral.no_diregular_3r_spectral_of_r_ge_8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.EllipsoidSpectral.no_diregular_3r_spectral_of_r_ge_8

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.pointwise_ceilings_and_t_pinch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.pointwise_ceilings_and_t_pinch

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.q0_gt_two_at_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.q0_gt_two_at_q3

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.m_ge_q_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.m_ge_q_add_two

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.neg_quad_strict_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.neg_quad_strict_sign

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.proper_submatrix_PSD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.proper_submatrix_PSD

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.proper_submatrix_PSD_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.proper_submatrix_PSD_rev

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.pair_minor_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.pair_minor_nonneg

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.vectorDeletion_master_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.vectorDeletion_master_ineq

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.vectorDeletion_mSub_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.vectorDeletion_mSub_ineq

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.ker_eq_span_w' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.ker_eq_span_w

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.oneVertexDeletion_degree_tightened' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.oneVertexDeletion_degree_tightened

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.ratio_bounds_of_deg_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.ratio_bounds_of_deg_one

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.pair_symmDiff_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.pair_symmDiff_separation

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.bridge_of_outdeg_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.bridge_of_outdeg_eq_one

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.harmonic_eig_and_gap_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.harmonic_eig_and_gap_bound

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.hmam_inv_q0_sq_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.hmam_inv_q0_sq_bound

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.kVertexDeletion_exact_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.kVertexDeletion_exact_identity

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.subsetBoundary_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.subsetBoundary_ineq

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.secondNeighborhood_floor_allq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.secondNeighborhood_floor_allq

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.q0_gt_eleven_fifths_at_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.q0_gt_eleven_fifths_at_q3

/--
info: 'LeanCH.DirectCapstone.ComplexSchur.exists_unitary_upperTriangular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ComplexSchur.exists_unitary_upperTriangular

/--
info: 'LeanCH.DirectCapstone.ComplexSchur.schur_inv_frobenius_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ComplexSchur.schur_inv_frobenius_le

/--
info: 'LeanCH.DirectCapstone.ComplexSchur.multiset_conj_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ComplexSchur.multiset_conj_split

/--
info: 'LeanCH.DirectCapstone.EllipsoidSpectral.outRegular_psd_implies_inRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.EllipsoidSpectral.outRegular_psd_implies_inRegular

/--
info: 'LeanCH.DirectCapstone.EllipsoidSpectral.reduced_B_spectral_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.EllipsoidSpectral.reduced_B_spectral_data

/--
info: 'LeanCH.DirectCapstone.EllipsoidSpectral.no_outRegular_3r_spectral_of_r_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.EllipsoidSpectral.no_outRegular_3r_spectral_of_r_ge_6

/--
info: 'LeanCH.DirectCapstone.EllipsoidSpectral.no_outRegular_4r_spectral_of_r_ge_8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.EllipsoidSpectral.no_outRegular_4r_spectral_of_r_ge_8

/--
info: 'LeanCH.DirectCapstone.isQFree_trace_pow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.isQFree_trace_pow_eq_zero

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.degreeVariance_and_outRegular_q0_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.degreeVariance_and_outRegular_q0_le

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.q0_lt_and_nonuniform_of_outRegular_3r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.q0_lt_and_nonuniform_of_outRegular_3r

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.q0_lt_and_nonuniform_of_outRegular_4r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.q0_lt_and_nonuniform_of_outRegular_4r

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.q0_gt_53_20_at_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.q0_gt_53_20_at_q3

/--
info: 'LeanCH.DirectCapstone.exists_purePSDCriticalCore_of_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_purePSDCriticalCore_of_fail

/--
info: 'LeanCH.DirectCapstone.amgm_delta_identities' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.amgm_delta_identities

/--
info: 'LeanCH.DirectCapstone.mW2_bound_of_amgm_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.mW2_bound_of_amgm_delta

/--
info: 'LeanCH.DirectCapstone.quintic_spectral_contradiction_r_ge_7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.quintic_spectral_contradiction_r_ge_7

/--
info: 'LeanCH.DirectCapstone.EllipsoidSpectral.exists_orthonormal_compl_ones' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.EllipsoidSpectral.exists_orthonormal_compl_ones

/--
info: 'LeanCH.DirectCapstone.EllipsoidSpectral.Bred_inv_frob_le_of_G_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.EllipsoidSpectral.Bred_inv_frob_le_of_G_dom

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.amgm_oneVertexDeletion_master' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.amgm_oneVertexDeletion_master

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.inv_q0_sq_sub_inv_q_sq_le_avgDeg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.inv_q0_sq_sub_inv_q_sq_le_avgDeg

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.signed_total_domination_q0_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.signed_total_domination_q0_le

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.no_outRegular_of_sub_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.no_outRegular_of_sub_threshold

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.no_outRegular_le_3r_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.no_outRegular_le_3r_sub_one

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.no_outRegular_le_4r_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.no_outRegular_le_4r_sub_one

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.mW2_bound_of_outRegular_3r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.mW2_bound_of_outRegular_3r

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.no_outRegular_3r_nonuniform_of_r_ge_7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.no_outRegular_3r_nonuniform_of_r_ge_7

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_lt_mSubFracCopos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_lt_mSubFracCopos

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.minOutDeg_and_minInDeg_lt_third' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.minOutDeg_and_minInDeg_lt_third

/--
info: 'LeanCH.DirectCapstone.literal_CH4_sub_one_of_lt_mSubFracCopos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH4_sub_one_of_lt_mSubFracCopos

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.minOutDeg_and_minInDeg_le_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.minOutDeg_and_minInDeg_le_quarter

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.inv_q0_sq_sub_inv_q_sq_le_avgDeg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.inv_q0_sq_sub_inv_q_sq_le_avgDeg

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.signed_total_domination_q0_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.signed_total_domination_q0_le

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_outRegular_3r_nonuniform_of_r_ge_7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_outRegular_3r_nonuniform_of_r_ge_7

/--
info: 'LeanCH.DirectCapstone.EllipsoidSpectral.barycenter_ellipsoid_trace_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.EllipsoidSpectral.barycenter_ellipsoid_trace_bound

/--
info: 'LeanCH.DirectCapstone.EllipsoidSpectral.Bred_inv_frob_le_of_Pperp_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.EllipsoidSpectral.Bred_inv_frob_le_of_Pperp_dom

/--
info: 'LeanCH.DirectCapstone.EllipsoidSpectral.reduced_B_spectral_data_subpsd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.EllipsoidSpectral.reduced_B_spectral_data_subpsd

/--
info: 'LeanCH.DirectCapstone.EllipsoidSpectral.no_outRegular_3r_subpsd_of_r_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.EllipsoidSpectral.no_outRegular_3r_subpsd_of_r_ge_6

/--
info: 'LeanCH.DirectCapstone.EllipsoidSpectral.no_outRegular_4r_subpsd_of_r_ge_8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.EllipsoidSpectral.no_outRegular_4r_subpsd_of_r_ge_8

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.no_outRegular_3r_barycenter_of_r_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.no_outRegular_3r_barycenter_of_r_ge_6

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.no_outRegular_4r_nonuniform_of_r_ge_8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.no_outRegular_4r_nonuniform_of_r_ge_8

/--
info: 'LeanCH.DirectCapstone.literal_CH4_of_lt_mSubFracCopos_r_ge_8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH4_of_lt_mSubFracCopos_r_ge_8

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.minOutDeg_and_minInDeg_lt_quarter_of_ge_29' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.minOutDeg_and_minInDeg_lt_quarter_of_ge_29

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_outRegular_3r_barycenter_of_r_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_outRegular_3r_barycenter_of_r_ge_6

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_outRegular_4r_nonuniform_of_r_ge_8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_outRegular_4r_nonuniform_of_r_ge_8


/--
info: 'LeanCH.DirectCapstone.TournamentClosure.skew_minimax' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TournamentClosure.skew_minimax

/--
info: 'LeanCH.DirectCapstone.TournamentClosure.farkas_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TournamentClosure.farkas_pair

/--
info: 'LeanCH.DirectCapstone.TournamentClosure.weighted_flow_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TournamentClosure.weighted_flow_F

/--
info: 'LeanCH.DirectCapstone.TournamentClosure.riemann_abs_le_huber' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TournamentClosure.riemann_abs_le_huber

/--
info: 'LeanCH.DirectCapstone.TournamentClosure.translatedHuber_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TournamentClosure.translatedHuber_nonneg

/--
info: 'LeanCH.DirectCapstone.TournamentClosure.mquadShift_all_tournaments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TournamentClosure.mquadShift_all_tournaments

/--
info: 'LeanCH.DirectCapstone.TournamentClosure.mquadShift_of_twoPathPreserving_tournament_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.TournamentClosure.mquadShift_of_twoPathPreserving_tournament_completion

/--
info: 'LeanCH.DirectCapstone.EllipsoidSpectral.q5_m5r1_septic_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.EllipsoidSpectral.q5_m5r1_septic_contradiction

/--
info: 'LeanCH.DirectCapstone.EllipsoidSpectral.exists_orthonormal_compl_unitVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.EllipsoidSpectral.exists_orthonormal_compl_unitVec

/--
info: 'LeanCH.DirectCapstone.EllipsoidSpectral.unitVec_ellipsoid_trace_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.EllipsoidSpectral.unitVec_ellipsoid_trace_bound

/--
info: 'LeanCH.DirectCapstone.EllipsoidSpectral.irregular_Ereg_subpsd_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.EllipsoidSpectral.irregular_Ereg_subpsd_bound

/--
info: 'LeanCH.DirectCapstone.EllipsoidSpectral.no_outRegular_5r_sub_one_subpsd_of_r_ge_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.EllipsoidSpectral.no_outRegular_5r_sub_one_subpsd_of_r_ge_4

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.no_outRegular_le_5r_sub_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.no_outRegular_le_5r_sub_two

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.no_outRegular_5r_sub_one_of_r_ge_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.no_outRegular_5r_sub_one_of_r_ge_4

/--
info: 'LeanCH.DirectCapstone.literal_CH5_sub_one_of_lt_mSubFracCopos_r_ge_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH5_sub_one_of_lt_mSubFracCopos_r_ge_4

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.minOutDeg_and_minInDeg_le_fifth_of_ge_15' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.minOutDeg_and_minInDeg_le_fifth_of_ge_15

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.degree_weight_identities' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.degree_weight_identities

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.outRegular_q0_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.outRegular_q0_sq_eq

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.outRegular_q0_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.outRegular_q0_sq_eq

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.weighted_hmam_trace_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.weighted_hmam_trace_bound

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.weighted_hmam_trace_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.weighted_hmam_trace_bound

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.unweighted_flow_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.unweighted_flow_P

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.weighted_flow_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.weighted_flow_P

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.weighted_hall_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.weighted_hall_sum_le

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.weighted_bcct_tournament' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.weighted_bcct_tournament

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.weighted_bcct_contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.weighted_bcct_contraction

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.balanced_residual_expW_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.balanced_residual_expW_ge

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.balanced_phiW_residual_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.balanced_phiW_residual_ge

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.weighted_conjE_of_saturated_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.weighted_conjE_of_saturated_balanced

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.mquadShift_of_saturated_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.mquadShift_of_saturated_balanced

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.tightCirculant_q3_saturated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.tightCirculant_q3_saturated

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.arcPeel_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.arcPeel_mono

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.exists_min_phiAbs_no_pos_to_neg_arc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.exists_min_phiAbs_no_pos_to_neg_arc

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.exists_regular_tournament_embedding_of_eulerian_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.exists_regular_tournament_embedding_of_eulerian_odd

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.exists_regular_tournament_embedding_of_eulerian_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.exists_regular_tournament_embedding_of_eulerian_even

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.bipartite_n2_deg_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.bipartite_n2_deg_eq

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.bipartite_arc_deg_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.bipartite_arc_deg_eq

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.eulerian_outStar_bipartite_hall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.eulerian_outStar_bipartite_hall

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.cycle_subgraph_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.cycle_subgraph_expansion

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.weighted_n2_sub_arcs_eq_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.weighted_n2_sub_arcs_eq_free

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.freeArc_bipN_subset_nonEdge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.freeArc_bipN_subset_nonEdge

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.eulerian_subdeg_one_bipartite_hall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.eulerian_subdeg_one_bipartite_hall

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.eulerian_maxDeg_one_conjE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.eulerian_maxDeg_one_conjE

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.balanced_outStar_bipartite_hall_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.balanced_outStar_bipartite_hall_weighted

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.tourn_freeArc_subset_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.tourn_freeArc_subset_residual

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.outRegular_tourn_freeArc_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.outRegular_tourn_freeArc_empty

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.weighted_ext_arcPeel_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.weighted_ext_arcPeel_mono

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.freeArc_matching_peel_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.freeArc_matching_peel_mono

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.oriented_subdeg_one_bipartite_hall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.oriented_subdeg_one_bipartite_hall

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.oriented_freeMaxDeg_one_phiAbs_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.oriented_freeMaxDeg_one_phiAbs_half

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.eulerian_global_cut_sq_fwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.eulerian_global_cut_sq_fwd

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.eulerian_global_cut_sq_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.eulerian_global_cut_sq_bound

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.weighted_conjE_of_balanced_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.weighted_conjE_of_balanced_split

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.eulerian_deg_n2_ge_sq_sub_tt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.eulerian_deg_n2_ge_sq_sub_tt

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.diregular_n2_ge_arcs_sub_tt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.diregular_n2_ge_arcs_sub_tt

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.balanced_tournament_core_pointwise_n2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.balanced_tournament_core_pointwise_n2

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.weighted_conjE_balanced_tournament_core_peel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.weighted_conjE_balanced_tournament_core_peel

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.weighted_conjE_of_balanced_tournament_core_peel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.weighted_conjE_of_balanced_tournament_core_peel

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.irregular_outDeg_variance_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.irregular_outDeg_variance_lower_bound

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.irregular_inDeg_variance_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.irregular_inDeg_variance_lower_bound

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_le_3r_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_le_3r_sub_one

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_one_of_ge_2r_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_one_of_ge_2r_add_one

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_one_of_ge_2r_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_one_of_ge_2r_add_one

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_two_of_low_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_two_of_low_le

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_two_of_low_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_two_of_low_le

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.balanced_no_trans_tri_bipartite_hall_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.balanced_no_trans_tri_bipartite_hall_weighted

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.eulerian_no_trans_tri_bipartite_hall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.eulerian_no_trans_tri_bipartite_hall

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.eulerian_diamond_excess_bipartite_hall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.eulerian_diamond_excess_bipartite_hall

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.eulerian_no_nonEdge_diamond_bipartite_hall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.eulerian_no_nonEdge_diamond_bipartite_hall

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.irregular_cubic_schur_vminus_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.irregular_cubic_schur_vminus_bound

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_3r_of_r_ge_9' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_3r_of_r_ge_9

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_le_3r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_le_3r

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_one_of_three_fifths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_one_of_three_fifths

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_one_of_three_fifths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_one_of_three_fifths

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_two_of_four_fifths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_two_of_four_fifths

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_two_of_four_fifths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_two_of_four_fifths

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.balanced_S_weighted_avg_cut_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.balanced_S_weighted_avg_cut_ge

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.balanced_S_weighted_avg_cut_in_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.balanced_S_weighted_avg_cut_in_ge

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.freeArc_fwd_bwd_weighted_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.freeArc_fwd_bwd_weighted_sum_le

/--
info: 'LeanCH.DirectCapstone.OrientedClosure.balanced_disjoint_fb_onesided_bipartite_hall_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.OrientedClosure.balanced_disjoint_fb_onesided_bipartite_hall_weighted

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.irregular_cubic_schur_conj_tr2_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.irregular_cubic_schur_conj_tr2_bound

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_one_of_eleven_twentieths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_one_of_eleven_twentieths

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_one_of_eleven_twentieths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_one_of_eleven_twentieths

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_one_of_eight_fifteenths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_one_of_eight_fifteenths

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_one_of_eight_fifteenths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_one_of_eight_fifteenths

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_one_of_thirteen_twentyfifths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_one_of_thirteen_twentyfifths

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_one_of_thirteen_twentyfifths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_one_of_thirteen_twentyfifths

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_two_of_nineteen_twentyfifths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_two_of_nineteen_twentyfifths

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_two_of_nineteen_twentyfifths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_two_of_nineteen_twentyfifths

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_two_of_three_quarters' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_two_of_three_quarters

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_two_of_three_quarters' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_two_of_three_quarters

/--
info: 'LeanCH.DirectCapstone.exists_orthonormal_compl_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_orthonormal_compl_unit

/--
info: 'LeanCH.DirectCapstone.unit_ellipsoid_trace_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.unit_ellipsoid_trace_bound

/--
info: 'LeanCH.DirectCapstone.rank1_schur_diag_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.rank1_schur_diag_dom

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalCore.weighted_ellipsoid_similarity_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalCore.weighted_ellipsoid_similarity_bound

/--
info: 'LeanCH.DirectCapstone.vectorNormUsq_parametric_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsq_parametric_identity

/--
info: 'LeanCH.DirectCapstone.vectorNormUsq_meanZero_nonedge_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsq_meanZero_nonedge_gap

/--
info: 'LeanCH.DirectCapstone.sliceNonedgeSPN_of_reverseEqualizer_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.sliceNonedgeSPN_of_reverseEqualizer_gap

/--
info: 'LeanCH.DirectCapstone.sliceNonedgeSPN_of_inRegular_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.sliceNonedgeSPN_of_inRegular_gap

/--
info: 'LeanCH.DirectCapstone.sliceNonedgeSPN_q2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.sliceNonedgeSPN_q2

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_sliceNonedgeSPN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_sliceNonedgeSPN

/--
info: 'LeanCH.DirectCapstone.vectorNormUsq_support_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsq_support_mono

/--
info: 'LeanCH.DirectCapstone.transitiveTournament_scalar_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.transitiveTournament_scalar_bound

/--
info: 'LeanCH.DirectCapstone.vectorNormUsq_transitiveTournament_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsq_transitiveTournament_gap

/--
info: 'LeanCH.DirectCapstone.vectorNormUsq_transitiveTournament_all_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.vectorNormUsq_transitiveTournament_all_q

/--
info: 'LeanCH.DirectCapstone.sliceNonedgeSPN_transitiveTournament' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.sliceNonedgeSPN_transitiveTournament

/--
info: 'LeanCH.DirectCapstone.UnitCapRefutationQ2.isQFree_two' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitCapRefutationQ2.isQFree_two

/--
info: 'LeanCH.DirectCapstone.UnitCapRefutationQ2.stronglyConnected' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitCapRefutationQ2.stronglyConnected

/--
info: 'LeanCH.DirectCapstone.UnitCapRefutationQ2.not_simultaneous_unitCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitCapRefutationQ2.not_simultaneous_unitCap

/--
info: 'LeanCH.DirectCapstone.exists_not_simultaneous_unitCap_q2_n8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_not_simultaneous_unitCap_q2_n8

/--
info: 'LeanCH.DirectCapstone.nonedgeThinningVec_of_primal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.nonedgeThinningVec_of_primal

/--
info: 'LeanCH.DirectCapstone.hasNonedgeThinning_iff_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.hasNonedgeThinning_iff_affine

/--
info: 'LeanCH.DirectCapstone.nonedgeThinningEnergy_outClosed_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.nonedgeThinningEnergy_outClosed_le

/--
info: 'LeanCH.DirectCapstone.nonedgeThinningVec_of_outClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.nonedgeThinningVec_of_outClosed

/--
info: 'LeanCH.DirectCapstone.hasNonedgeThinning_of_outClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.hasNonedgeThinning_of_outClosed

/--
info: 'LeanCH.DirectCapstone.hasNonedgeThinning_of_sink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.hasNonedgeThinning_of_sink

/--
info: 'LeanCH.DirectCapstone.hasNonedgeThinning_transitiveTournament' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.hasNonedgeThinning_transitiveTournament

/--
info: 'LeanCH.DirectCapstone.hasNonedgeThinning_of_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.hasNonedgeThinning_of_source

/--
info: 'LeanCH.DirectCapstone.hasNonedgeThinning_tightCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.hasNonedgeThinning_tightCycle

/--
info: 'LeanCH.DirectCapstone.nonedgeThinningVec_subst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.nonedgeThinningVec_subst

/--
info: 'LeanCH.DirectCapstone.hasNonedgeThinning_subst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.hasNonedgeThinning_subst

/--
info: 'LeanCH.DirectCapstone.sliceNonedgeSPN_of_nonedgeThinningVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.sliceNonedgeSPN_of_nonedgeThinningVec

/--
info: 'LeanCH.DirectCapstone.exists_terminal_outClosed_scc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_terminal_outClosed_scc

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_strong_nonedgeThinningVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_strong_nonedgeThinningVec

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_strong_hasNonedgeThinning' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_strong_hasNonedgeThinning

/--
info: 'LeanCH.DirectCapstone.residualPlus_extends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.residualPlus_extends

/--
info: 'LeanCH.DirectCapstone.residualPlus_isQFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.residualPlus_isQFree

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.residual_self_eq_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.residual_self_eq_singleton

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.phiW_residual_self_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.phiW_residual_self_eq

/--
info: 'LeanCH.DirectCapstone.phiW_self_eq_secondN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.phiW_self_eq_secondN

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.plusG_closedOutN_eq_compl_inN_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.plusG_closedOutN_eq_compl_inN_q3

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.expW_union_nonNeighbors_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.expW_union_nonNeighbors_q3

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.not_isWSaturated_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.not_isWSaturated_q3

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.exists_nonSaturation_cut_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.exists_nonSaturation_cut_q3

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.exists_nonSaturation_cut_rev_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.exists_nonSaturation_cut_rev_q3

/--
info: 'LeanCH.DirectCapstone.PurePSDCriticalObstruction.exists_strict_minimizing_extension_q3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PurePSDCriticalObstruction.exists_strict_minimizing_extension_q3

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_mixed_neighborhood_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_mixed_neighborhood_bound

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_weighted_mixed_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_weighted_mixed_neighborhood

/--
info: 'LeanCH.DirectCapstone.ThinningDual.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ThinningDual.uniform

/--
info: 'LeanCH.DirectCapstone.ThinningDual.matrix_of_vector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ThinningDual.matrix_of_vector

/--
info: 'LeanCH.DirectCapstone.hasNonedgeThinning_iff_vector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.hasNonedgeThinning_iff_vector

/--
info: 'LeanCH.DirectCapstone.Brownian.min_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Brownian.min_bound

/--
info: 'LeanCH.DirectCapstone.Brownian.weight_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Brownian.weight_symm

/--
info: 'LeanCH.DirectCapstone.Brownian.weight_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Brownian.weight_self

/--
info: 'LeanCH.DirectCapstone.Brownian.weight_miss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Brownian.weight_miss

/--
info: 'LeanCH.DirectCapstone.Brownian.weight_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Brownian.weight_range

/--
info: 'LeanCH.DirectCapstone.Brownian.weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Brownian.weighted

/--
info: 'LeanCH.DirectCapstone.Brownian.laws' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Brownian.laws

/--
info: 'LeanCH.DirectCapstone.hasNonedgeThinning_bipartite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.hasNonedgeThinning_bipartite

/--
info: 'LeanCH.DirectCapstone.nonedgeThinningVec_bipartite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.nonedgeThinningVec_bipartite

/--
info: 'LeanCH.DirectCapstone.MixedExample.free' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.MixedExample.free

/--
info: 'LeanCH.DirectCapstone.MixedExample.weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.MixedExample.weighted

/--
info: 'LeanCH.DirectCapstone.MixedExample.lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.MixedExample.lift

/--
info: 'LeanCH.DirectCapstone.MixedExample.unweighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.MixedExample.unweighted

/--
info: 'LeanCH.DirectCapstone.MixedExample.not_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.MixedExample.not_weighted

/--
info: 'LeanCH.DirectCapstone.MixedExample.not_unweighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.MixedExample.not_unweighted

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.vector_of_thinning' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.vector_of_thinning

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.thinning_of_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.thinning_of_packing

/--
info: 'LeanCH.DirectCapstone.NonedgeEnergy.thinning_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.NonedgeEnergy.thinning_interval

/--
info: 'LeanCH.DirectCapstone.selectorCost_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.selectorCost_smul

/--
info: 'LeanCH.DirectCapstone.SelectorBound.scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorBound.scalar

/--
info: 'LeanCH.DirectCapstone.SelectorBound.smallRow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorBound.smallRow

/--
info: 'LeanCH.DirectCapstone.SelectorBound.law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorBound.law

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.no_selector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.no_selector

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_selector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_selector

/--
info: 'LeanCH.DirectCapstone.SelectorBound.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorBound.lower

/--
info: 'LeanCH.DirectCapstone.SelectorTest.exists_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorTest.exists_bound

/--
info: 'LeanCH.DirectCapstone.selectorLocal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.selectorLocal_iff

/--
info: 'LeanCH.DirectCapstone.SelectorFiber.collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorFiber.collision

/--
info: 'LeanCH.DirectCapstone.SelectorFiber.row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorFiber.row

/--
info: 'LeanCH.DirectCapstone.SelectorFiber.test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorFiber.test

/--
info: 'LeanCH.DirectCapstone.SelectorFiber.exists_local' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorFiber.exists_local

/--
info: 'LeanCH.DirectCapstone.selector_of_local_sinks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.selector_of_local_sinks

/--
info: 'LeanCH.DirectCapstone.SelectorPacking.vector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorPacking.vector

/--
info: 'LeanCH.DirectCapstone.SelectorPacking.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorPacking.bound

/--
info: 'LeanCH.DirectCapstone.SelectorPacking.pack_of_permutations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorPacking.pack_of_permutations

/--
info: 'LeanCH.DirectCapstone.SelectorPacking.radius_of_permutations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorPacking.radius_of_permutations

/--
info: 'LeanCH.DirectCapstone.SelectorPacking.interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorPacking.interval

/--
info: 'LeanCH.DirectCapstone.SelectorSix.free' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorSix.free

/--
info: 'LeanCH.DirectCapstone.SelectorSix.no_local' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorSix.no_local

/--
info: 'LeanCH.DirectCapstone.SelectorSix.radius_works' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorSix.radius_works

/--
info: 'LeanCH.DirectCapstone.SelectorBlocks.saving_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorBlocks.saving_nn

/--
info: 'LeanCH.DirectCapstone.SelectorBlocks.split_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorBlocks.split_cost

/--
info: 'LeanCH.DirectCapstone.SelectorBlocks.combine_local' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorBlocks.combine_local

/--
info: 'LeanCH.DirectCapstone.SelectorBlocks.combine_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorBlocks.combine_bound

/--
info: 'LeanCH.DirectCapstone.SelectorBlocks.restricted_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorBlocks.restricted_law

/--
info: 'LeanCH.DirectCapstone.SelectorBlocks.budget_of_covered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorBlocks.budget_of_covered

/--
info: 'LeanCH.DirectCapstone.SelectorBlocks.covered_of_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorBlocks.covered_of_diagonal

/--
info: 'LeanCH.DirectCapstone.SelectorBlocks.covered_of_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorBlocks.covered_of_uniform

/--
info: 'LeanCH.DirectCapstone.SelectorBlocks.of_restricted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorBlocks.of_restricted

/--
info: 'LeanCH.DirectCapstone.SelectorBlocks.partial_targets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorBlocks.partial_targets

/--
info: 'LeanCH.DirectCapstone.SelectorBlocks.full_targets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorBlocks.full_targets

/--
info: 'LeanCH.DirectCapstone.SelectorLocal.radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorLocal.radius

/--
info: 'LeanCH.DirectCapstone.SelectorRadius.local_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorRadius.local_three

/--
info: 'LeanCH.DirectCapstone.selectorRadius_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.selectorRadius_iff

/--
info: 'LeanCH.DirectCapstone.UnitLoads.ShiftFirst.strongly_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.UnitLoads.ShiftFirst.strongly_connected

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_radius_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_radius_test

/--
info: 'LeanCH.DirectCapstone.SelectorBlocks.full_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorBlocks.full_radius

/--
info: 'LeanCH.DirectCapstone.fracDomNonedge_of_deficitFDN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.fracDomNonedge_of_deficitFDN

/--
info: 'LeanCH.DirectCapstone.oneVecCH_of_fracDomNonedge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.oneVecCH_of_fracDomNonedge

/--
info: 'LeanCH.DirectCapstone.fracDomNonedge_sharp_of_deficitFDN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.fracDomNonedge_sharp_of_deficitFDN

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_fracDomNonedge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_fracDomNonedge

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_deficitFDN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_deficitFDN

/--
info: 'LeanCH.DirectCapstone.deficitFDN_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.deficitFDN_mono

/--
info: 'LeanCH.DirectCapstone.deficitFDN_oneWayCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.deficitFDN_oneWayCut

/--
info: 'LeanCH.DirectCapstone.deficitFDN_support_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.deficitFDN_support_mono

/--
info: 'LeanCH.DirectCapstone.deficitFDN_subst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.deficitFDN_subst

/--
info: 'LeanCH.DirectCapstone.deficitFDN_vertex_delete_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.deficitFDN_vertex_delete_cancel

/--
info: 'LeanCH.DirectCapstone.fracDomNonedge_of_seymourDual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.fracDomNonedge_of_seymourDual

/--
info: 'LeanCH.DirectCapstone.fracDomNonedge_z_equalized_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.fracDomNonedge_z_equalized_bound

/--
info: 'LeanCH.DirectCapstone.weighted_CH3_of_fourFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.weighted_CH3_of_fourFree

/--
info: 'LeanCH.DirectCapstone.fourFree_oneVecCH_q3_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.fourFree_oneVecCH_q3_sharp

/--
info: 'LeanCH.DirectCapstone.oneVecCH_q3_of_fourFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.oneVecCH_q3_of_fourFree

/--
info: 'LeanCH.DirectCapstone.SeymourCapExample.stationary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCapExample.stationary

/--
info: 'LeanCH.DirectCapstone.SeymourCapExample.no_third' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCapExample.no_third

/--
info: 'LeanCH.DirectCapstone.SeymourCapExample.attained' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SeymourCapExample.attained

/--
info: 'LeanCH.DirectCapstone.fracDomNonedge_of_averagedSeymour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.fracDomNonedge_of_averagedSeymour

/--
info: 'LeanCH.DirectCapstone.fdnMinimum_multiplier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.fdnMinimum_multiplier

/--
info: 'LeanCH.DirectCapstone.fracDomNonedge_of_averagedMin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.fracDomNonedge_of_averagedMin

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_averagedMin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_averagedMin

/--
info: 'LeanCH.DirectCapstone.fdnMinimum_kkt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.fdnMinimum_kkt

/--
info: 'LeanCH.DirectCapstone.DomPrices.Cert.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DomPrices.Cert.bound

/--
info: 'LeanCH.DirectCapstone.DomPrices.Covers.fdn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DomPrices.Covers.fdn

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_domPrices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_domPrices

/--
info: 'LeanCH.DirectCapstone.DomPrices.Exterior.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DomPrices.Exterior.cover

/--
info: 'LeanCH.DirectCapstone.DomPrices.Dan27Rev.free' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DomPrices.Dan27Rev.free

/--
info: 'LeanCH.DirectCapstone.DomPrices.Dan27Rev.fdn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DomPrices.Dan27Rev.fdn

/--
info: 'LeanCH.DirectCapstone.DomPrices.Dan27Rev.oneVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DomPrices.Dan27Rev.oneVec

/--
info: 'LeanCH.DirectCapstone.SquareFreeFDN.strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareFreeFDN.strict

/--
info: 'LeanCH.DirectCapstone.fracDomNonedge_three_of_fourFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.fracDomNonedge_three_of_fourFree

/--
info: 'LeanCH.DirectCapstone.DomPrices.erase_of_not_rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DomPrices.erase_of_not_rigid

/--
info: 'LeanCH.DirectCapstone.DomPrices.reduce' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DomPrices.reduce

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_residualPrices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_residualPrices

/--
info: 'LeanCH.DirectCapstone.nonEdgeQuad_eq_of_inLoad_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.nonEdgeQuad_eq_of_inLoad_zero

/--
info: 'LeanCH.DirectCapstone.rigid_ker_zero_on_forced_meanZero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.rigid_ker_zero_on_forced_meanZero

/--
info: 'LeanCH.DirectCapstone.rigid_allMin_ker_meanZero_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.rigid_allMin_ker_meanZero_eq_zero

/--
info: 'LeanCH.DirectCapstone.rigid_allMin_ker_dim_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.rigid_allMin_ker_dim_le_one

/--
info: 'LeanCH.DirectCapstone.rigid_ker_sq_lt_sum_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.rigid_ker_sq_lt_sum_sq

/--
info: 'LeanCH.DirectCapstone.maxFree_inN_subset_edge_and_outN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.maxFree_inN_subset_edge_and_outN

/--
info: 'LeanCH.DirectCapstone.maxFree_inN_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.maxFree_inN_injective

/--
info: 'LeanCH.DirectCapstone.maxFree_rigid_outN_inter_J_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.maxFree_rigid_outN_inter_J_strict

/--
info: 'LeanCH.DirectCapstone.domPrices_full_exists_supp_J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.domPrices_full_exists_supp_J

/--
info: 'LeanCH.DirectCapstone.domPrices_full_le_dual_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.domPrices_full_le_dual_eq

/--
info: 'LeanCH.DirectCapstone.domPrices_nonneg_le_dual_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.domPrices_nonneg_le_dual_ge

/--
info: 'LeanCH.DirectCapstone.domPrices_full_of_fdn_tight_on_J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.domPrices_full_of_fdn_tight_on_J

/--
info: 'LeanCH.DirectCapstone.fdn_mass_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.fdn_mass_identity

/--
info: 'LeanCH.DirectCapstone.fdn_composite_outLoad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.fdn_composite_outLoad

/--
info: 'LeanCH.DirectCapstone.fdn_composite_nonEdgeQuad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.fdn_composite_nonEdgeQuad

/--
info: 'LeanCH.DirectCapstone.deficitFDN_composite_nonEdgeQuad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.deficitFDN_composite_nonEdgeQuad

/--
info: 'LeanCH.DirectCapstone.fdn_tight_weighted_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.fdn_tight_weighted_gap

/--
info: 'LeanCH.DirectCapstone.deficitHessian_meanZero_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.deficitHessian_meanZero_identity

/--
info: 'LeanCH.DirectCapstone.deficitHessian_meanZero_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.deficitHessian_meanZero_norm_bound

/--
info: 'LeanCH.DirectCapstone.maxFree3_nonEdge_twoPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.maxFree3_nonEdge_twoPath

/--
info: 'LeanCH.DirectCapstone.twoPathLock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.twoPathLock

/--
info: 'LeanCH.DirectCapstone.maxFree_mem_J_fourCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.maxFree_mem_J_fourCycle

/--
info: 'LeanCH.DirectCapstone.quadExcess_neg_of_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.quadExcess_neg_of_sum_le

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_quadOneVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_quadOneVec

/--
info: 'LeanCH.DirectCapstone.starPlus_of_starPlusYP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.starPlus_of_starPlusYP

/--
info: 'LeanCH.DirectCapstone.starPlus_of_starPlusDual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.starPlus_of_starPlusDual

/--
info: 'LeanCH.DirectCapstone.quadOneVec_of_starPlus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.quadOneVec_of_starPlus

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_starPlus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_starPlus

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_starPlusDual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_starPlusDual

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_starPlusYP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_starPlusYP

/--
info: 'LeanCH.DirectCapstone.starPlus_of_source_and_sink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.starPlus_of_source_and_sink

/--
info: 'LeanCH.DirectCapstone.starPlusDual_of_diregular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.starPlusDual_of_diregular

/--
info: 'LeanCH.DirectCapstone.maxFree_oneWayCut_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.maxFree_oneWayCut_complete

/--
info: 'LeanCH.DirectCapstone.maxFree_J_subset_of_oneWayCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.maxFree_J_subset_of_oneWayCut

/--
info: 'LeanCH.DirectCapstone.quadOneVec_oneWayCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.quadOneVec_oneWayCut

/--
info: 'LeanCH.DirectCapstone.quadRigid_of_rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.quadRigid_of_rigid

/--
info: 'LeanCH.DirectCapstone.quadExcess_erase_of_not_quadRigid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.quadExcess_erase_of_not_quadRigid

/--
info: 'LeanCH.DirectCapstone.starPlus_of_starPlusGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.starPlus_of_starPlusGraph

/--
info: 'LeanCH.DirectCapstone.quadOneVec_of_starPlus_sc_rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.quadOneVec_of_starPlus_sc_rigid

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_starPlusGraph_sc_rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_starPlusGraph_sc_rigid

/--
info: 'LeanCH.DirectCapstone.maxFree_forcedSlack_delete_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.maxFree_forcedSlack_delete_feasible

/--
info: 'LeanCH.DirectCapstone.fdn_composite_gap_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.fdn_composite_gap_identity

/--
info: 'LeanCH.DirectCapstone.fdn_quad_lt_sum_of_lt_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.fdn_quad_lt_sum_of_lt_three

/--
info: 'LeanCH.DirectCapstone.maxFree3_j_triangle_unlock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.maxFree3_j_triangle_unlock

/--
info: 'LeanCH.DirectCapstone.weighted_secondNeighborhood_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.weighted_secondNeighborhood_real

/--
info: 'LeanCH.DirectCapstone.weighted_secondNeighborhood_real_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.weighted_secondNeighborhood_real_rev

/--
info: 'LeanCH.DirectCapstone.seymourFisher_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.seymourFisher_forward

/--
info: 'LeanCH.DirectCapstone.seymourFisher_reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.seymourFisher_reverse

/--
info: 'LeanCH.DirectCapstone.starPlusGraph_of_seymourPack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.starPlusGraph_of_seymourPack

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_seymourPack_sc_rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_seymourPack_sc_rigid

/--
info: 'LeanCH.DirectCapstone.seymourPack_oneWayCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.seymourPack_oneWayCut

/--
info: 'LeanCH.DirectCapstone.oneVecRev_vertex_imbalance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.oneVecRev_vertex_imbalance

/--
info: 'LeanCH.DirectCapstone.quadExcess_kkt_ws1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.quadExcess_kkt_ws1

/--
info: 'LeanCH.DirectCapstone.quadExcess_kkt_ws3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.quadExcess_kkt_ws3

/--
info: 'LeanCH.DirectCapstone.quadExcess_kkt_ws_fwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.quadExcess_kkt_ws_fwd

/--
info: 'LeanCH.DirectCapstone.quadExcess_kkt_ws_fwd1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.quadExcess_kkt_ws_fwd1

/--
info: 'LeanCH.DirectCapstone.reciprocal_threshold_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.reciprocal_threshold_sandwich

/--
info: 'LeanCH.DirectCapstone.reciprocal_stochastic_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.reciprocal_stochastic_dom

/--
info: 'LeanCH.DirectCapstone.reciprocal_prod_sum_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.reciprocal_prod_sum_ge

/--
info: 'LeanCH.DirectCapstone.reciprocal_entropy_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.reciprocal_entropy_nonneg

/--
info: 'LeanCH.DirectCapstone.twoEqualizer_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.twoEqualizer_sum_eq

/--
info: 'LeanCH.DirectCapstone.twoEqualizer_cross_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.twoEqualizer_cross_budget

/--
info: 'LeanCH.DirectCapstone.twoEqualizer_cut_variance_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.twoEqualizer_cut_variance_floor

/--
info: 'LeanCH.DirectCapstone.Skew.load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.load

/--
info: 'LeanCH.DirectCapstone.Skew.first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.first

/--
info: 'LeanCH.DirectCapstone.Skew.First.support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.First.support

/--
info: 'LeanCH.DirectCapstone.Skew.First.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.First.nonneg

/--
info: 'LeanCH.DirectCapstone.Skew.First.unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.First.unit

/--
info: 'LeanCH.DirectCapstone.Skew.First.solve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.First.solve

/--
info: 'LeanCH.DirectCapstone.Skew.First.inverse_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.First.inverse_nn

/--
info: 'LeanCH.DirectCapstone.Skew.First.pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.First.pair

/--
info: 'LeanCH.DirectCapstone.Skew.stop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.stop

/--
info: 'LeanCH.DirectCapstone.Skew.last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.last

/--
info: 'LeanCH.DirectCapstone.Skew.First.at_last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.First.at_last

/--
info: 'LeanCH.DirectCapstone.Skew.First.large_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.First.large_turn

/--
info: 'LeanCH.DirectCapstone.Skew.mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.mass

/--
info: 'LeanCH.DirectCapstone.Skew.flip_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.flip_turn

/--
info: 'LeanCH.DirectCapstone.Skew.invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.invariant

/--
info: 'LeanCH.DirectCapstone.Skew.skew_part' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.skew_part

/--
info: 'LeanCH.DirectCapstone.Skew.difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.difference

/--
info: 'LeanCH.DirectCapstone.Skew.midpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.midpoint

/--
info: 'LeanCH.DirectCapstone.Skew.First.unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.First.unbounded

/--
info: 'LeanCH.DirectCapstone.Skew.First.normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.First.normalized

/--
info: 'LeanCH.DirectCapstone.Skew.First.zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.First.zero

/--
info: 'LeanCH.DirectCapstone.Skew.First.singular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.First.singular

/--
info: 'LeanCH.DirectCapstone.Skew.reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.reverse

/--
info: 'LeanCH.DirectCapstone.Skew.no_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.no_base

/--
info: 'LeanCH.DirectCapstone.Skew.boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.boundary

/--
info: 'LeanCH.DirectCapstone.Skew.First.back' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.First.back

/--
info: 'LeanCH.DirectCapstone.Skew.First.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.First.endpoint

/--
info: 'LeanCH.DirectCapstone.Skew.signed_arcs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.signed_arcs

/--
info: 'LeanCH.DirectCapstone.Skew.null_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.null_sign

/--
info: 'LeanCH.DirectCapstone.Skew.First.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.First.crossing

/--
info: 'LeanCH.DirectCapstone.Skew.First.not_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.First.not_bounded

/--
info: 'LeanCH.DirectCapstone.Skew.Through.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Skew.Through.excludes

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_skew' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_skew

/--
info: 'LeanCH.DirectCapstone.RowChoice.pick_load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.pick_load

/--
info: 'LeanCH.DirectCapstone.RowChoice.from_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.from_shift

/--
info: 'LeanCH.DirectCapstone.RowChoice.minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.minimal

/--
info: 'LeanCH.DirectCapstone.RowChoice.Core.support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Core.support

/--
info: 'LeanCH.DirectCapstone.RowChoice.Core.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Core.nonneg

/--
info: 'LeanCH.DirectCapstone.RowChoice.Core.unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Core.unit

/--
info: 'LeanCH.DirectCapstone.RowChoice.Core.solve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Core.solve

/--
info: 'LeanCH.DirectCapstone.RowChoice.Core.inverse_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Core.inverse_nn

/--
info: 'LeanCH.DirectCapstone.RowChoice.Core.lock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Core.lock

/--
info: 'LeanCH.DirectCapstone.RowChoice.Core.inverse_lock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Core.inverse_lock

/--
info: 'LeanCH.DirectCapstone.RowChoice.Core.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Core.nonempty

/--
info: 'LeanCH.DirectCapstone.RowChoice.Core.reverse_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Core.reverse_gain

/--
info: 'LeanCH.DirectCapstone.RowChoice.Core.proper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Core.proper

/--
info: 'LeanCH.DirectCapstone.RowChoice.Core.no_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Core.no_joint

/--
info: 'LeanCH.DirectCapstone.RowChoice.Same.common' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Same.common

/--
info: 'LeanCH.DirectCapstone.RowChoice.Same.restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Same.restrict

/--
info: 'LeanCH.DirectCapstone.RowChoice.same_iff_common' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.same_iff_common

/--
info: 'LeanCH.DirectCapstone.RowChoice.Joint.mix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Joint.mix

/--
info: 'LeanCH.DirectCapstone.RowChoice.Joint.bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Joint.bounded

/--
info: 'LeanCH.DirectCapstone.RowChoice.reverse_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.reverse_bounded

/--
info: 'LeanCH.DirectCapstone.RowChoice.Joint.rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Joint.rigid

/--
info: 'LeanCH.DirectCapstone.RowChoice.small_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.small_joint

/--
info: 'LeanCH.DirectCapstone.RowChoice.Core.child' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Core.child

/--
info: 'LeanCH.DirectCapstone.RowChoice.flat_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.flat_tree

/--
info: 'LeanCH.DirectCapstone.RowChoice.shift_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.shift_pos

/--
info: 'LeanCH.DirectCapstone.RowChoice.tree_of_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.tree_of_joint

/--
info: 'LeanCH.DirectCapstone.RowChoice.self_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.self_support

/--
info: 'LeanCH.DirectCapstone.RowChoice.interior_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.interior_support

/--
info: 'LeanCH.DirectCapstone.RowChoice.cut_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.cut_balance

/--
info: 'LeanCH.DirectCapstone.RowChoice.no_child_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.no_child_price

/--
info: 'LeanCH.DirectCapstone.RowChoice.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.lower

/--
info: 'LeanCH.DirectCapstone.RowChoice.shifted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.shifted

/--
info: 'LeanCH.DirectCapstone.RowChoice.no_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.no_endpoint

/--
info: 'LeanCH.DirectCapstone.RowChoice.full_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.full_zero

/--
info: 'LeanCH.DirectCapstone.RowChoice.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.witness

/--
info: 'LeanCH.DirectCapstone.RowChoice.force' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.force

/--
info: 'LeanCH.DirectCapstone.RowChoice.Core.no_same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Core.no_same

/--
info: 'LeanCH.DirectCapstone.RowChoice.Core.no_null_child' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Core.no_null_child

/--
info: 'LeanCH.DirectCapstone.RowChoice.Through.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Through.excludes

/--
info: 'LeanCH.DirectCapstone.RowChoice.SwitchThrough.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.SwitchThrough.excludes

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_row_choice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_row_choice

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_row_switch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_row_switch

/--
info: 'LeanCH.DirectCapstone.RowChoice.active_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.active_sum

/--
info: 'LeanCH.DirectCapstone.RowChoice.restrict_null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.restrict_null

/--
info: 'LeanCH.DirectCapstone.Tangent.no_rise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.no_rise

/--
info: 'LeanCH.DirectCapstone.Tangent.stationary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.stationary

/--
info: 'LeanCH.DirectCapstone.Tangent.turn_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.turn_rev

/--
info: 'LeanCH.DirectCapstone.Tangent.null_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.null_rev

/--
info: 'LeanCH.DirectCapstone.Tangent.turn_load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.turn_load

/--
info: 'LeanCH.DirectCapstone.Tangent.common_of_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.common_of_balanced

/--
info: 'LeanCH.DirectCapstone.Tangent.active_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.active_joint

/--
info: 'LeanCH.DirectCapstone.Tangent.boundary_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.boundary_sign

/--
info: 'LeanCH.DirectCapstone.Tangent.simple_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.simple_of_boundary

/--
info: 'LeanCH.DirectCapstone.Tangent.boundary_excluded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.boundary_excluded

/--
info: 'LeanCH.DirectCapstone.Tangent.simple_of_live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.simple_of_live

/--
info: 'LeanCH.DirectCapstone.Tangent.subset_game' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.subset_game

/--
info: 'LeanCH.DirectCapstone.Tangent.strict_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.strict_entry

/--
info: 'LeanCH.DirectCapstone.Tangent.completion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.completion

/--
info: 'LeanCH.DirectCapstone.Tangent.rev_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.rev_dot

/--
info: 'LeanCH.DirectCapstone.Tangent.uneven_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.uneven_ne

/--
info: 'LeanCH.DirectCapstone.Tangent.stationary_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.stationary_pair

/--
info: 'LeanCH.DirectCapstone.Tangent.full_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.full_pair

/--
info: 'LeanCH.DirectCapstone.Tangent.rigid_below' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.rigid_below

/--
info: 'LeanCH.DirectCapstone.Tangent.on_active' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.on_active

/--
info: 'LeanCH.DirectCapstone.Tangent.small_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.small_row

/--
info: 'LeanCH.DirectCapstone.Tangent.RigidBelow.support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.RigidBelow.support

/--
info: 'LeanCH.DirectCapstone.Tangent.collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.collapse

/--
info: 'LeanCH.DirectCapstone.Tangent.live_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.live_prime

/--
info: 'LeanCH.DirectCapstone.Tangent.tangent_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.tangent_prime

/--
info: 'LeanCH.DirectCapstone.Tangent.loads_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.loads_apply

/--
info: 'LeanCH.DirectCapstone.Tangent.Pair.load_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.Pair.load_sum

/--
info: 'LeanCH.DirectCapstone.Tangent.Pair.invertible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.Pair.invertible

/--
info: 'LeanCH.DirectCapstone.Tangent.Pair.solve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.Pair.solve

/--
info: 'LeanCH.DirectCapstone.Tangent.Pair.inverse_prices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.Pair.inverse_prices

/--
info: 'LeanCH.DirectCapstone.Tangent.Pair.curvature' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.Pair.curvature

/--
info: 'LeanCH.DirectCapstone.Tangent.Pair.strong' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.Pair.strong

/--
info: 'LeanCH.DirectCapstone.Tangent.descend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.descend

/--
info: 'LeanCH.DirectCapstone.Tangent.extract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.extract

/--
info: 'LeanCH.DirectCapstone.Tangent.Pair.no_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.Pair.no_joint

/--
info: 'LeanCH.DirectCapstone.Tangent.Pair.no_reverse_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.Pair.no_reverse_joint

/--
info: 'LeanCH.DirectCapstone.Tangent.Critical.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.Critical.excludes

/--
info: 'LeanCH.DirectCapstone.Tangent.necessary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.necessary

/--
info: 'LeanCH.DirectCapstone.Tangent.InverseTest.restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.InverseTest.restrict

/--
info: 'LeanCH.DirectCapstone.Tangent.Through.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.Through.excludes

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_tangent

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_inverse_symmetry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_inverse_symmetry

/--
info: 'LeanCH.DirectCapstone.Tangent.action_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.action_zero

/--
info: 'LeanCH.DirectCapstone.Tangent.action_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.action_affine

/--
info: 'LeanCH.DirectCapstone.Tangent.reflect_game' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.reflect_game

/--
info: 'LeanCH.DirectCapstone.Tangent.Pair.two_actions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.Pair.two_actions

/--
info: 'LeanCH.DirectCapstone.Tangent.weight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.weight_le

/--
info: 'LeanCH.DirectCapstone.Tangent.weight_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.weight_lt

/--
info: 'LeanCH.DirectCapstone.Tangent.pay_skew' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.pay_skew

/--
info: 'LeanCH.DirectCapstone.Tangent.collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.collision

/--
info: 'LeanCH.DirectCapstone.Tangent.Pair.no_repair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.Pair.no_repair

/--
info: 'LeanCH.DirectCapstone.Tangent.Pair.no_pass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.Pair.no_pass

/--
info: 'LeanCH.DirectCapstone.Tangent.pass_of_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.pass_of_signed

/--
info: 'LeanCH.DirectCapstone.Tangent.pass_of_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.pass_of_joint

/--
info: 'LeanCH.DirectCapstone.Tangent.pass_of_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.pass_of_symmetric

/--
info: 'LeanCH.DirectCapstone.Tangent.Pair.reverse_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.Pair.reverse_pair

/--
info: 'LeanCH.DirectCapstone.Tangent.LinearTest.restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.LinearTest.restrict

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_linear_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_linear_test

/--
info: 'LeanCH.DirectCapstone.Restore.balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Restore.balance

/--
info: 'LeanCH.DirectCapstone.Restore.settle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Restore.settle

/--
info: 'LeanCH.DirectCapstone.Restore.mixture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Restore.mixture

/--
info: 'LeanCH.DirectCapstone.Restore.mixed_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Restore.mixed_le

/--
info: 'LeanCH.DirectCapstone.Restore.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Restore.cover

/--
info: 'LeanCH.DirectCapstone.Restore.probability' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Restore.probability

/--
info: 'LeanCH.DirectCapstone.Restore.restore_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Restore.restore_one

/--
info: 'LeanCH.DirectCapstone.Restore.restore_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Restore.restore_joint

/--
info: 'LeanCH.DirectCapstone.Restore.interpolate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Restore.interpolate

/--
info: 'LeanCH.DirectCapstone.Restore.Family.combine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Restore.Family.combine

/--
info: 'LeanCH.DirectCapstone.Restore.mem_keep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Restore.mem_keep

/--
info: 'LeanCH.DirectCapstone.Restore.shrink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Restore.shrink

/--
info: 'LeanCH.DirectCapstone.Restore.monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Restore.monotone

/--
info: 'LeanCH.DirectCapstone.Restore.persistent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Restore.persistent

/--
info: 'LeanCH.DirectCapstone.Restore.stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Restore.stable

/--
info: 'LeanCH.DirectCapstone.Restore.Family.subset_pool' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Restore.Family.subset_pool

/--
info: 'LeanCH.DirectCapstone.Restore.pool_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Restore.pool_iff

/--
info: 'LeanCH.DirectCapstone.Restore.no_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Restore.no_left

/--
info: 'LeanCH.DirectCapstone.Restore.Through.restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Restore.Through.restrict

/--
info: 'LeanCH.DirectCapstone.Restore.no_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Restore.no_strict

/--
info: 'LeanCH.DirectCapstone.Restore.degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Restore.degree

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_restoration' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_restoration

/--
info: 'LeanCH.DirectCapstone.Rectify.extract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.extract

/--
info: 'LeanCH.DirectCapstone.Rectify.total_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.total_gain

/--
info: 'LeanCH.DirectCapstone.Rectify.failed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.failed

/--
info: 'LeanCH.DirectCapstone.Rectify.Pack.blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.Pack.blocks

/--
info: 'LeanCH.DirectCapstone.Rectify.follow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.follow

/--
info: 'LeanCH.DirectCapstone.Rectify.next_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.next_free

/--
info: 'LeanCH.DirectCapstone.Rectify.transpose_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.transpose_cover

/--
info: 'LeanCH.DirectCapstone.Rectify.restrict_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.restrict_cover

/--
info: 'LeanCH.DirectCapstone.Rectify.singles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.singles

/--
info: 'LeanCH.DirectCapstone.Rectify.first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.first

/--
info: 'LeanCH.DirectCapstone.Rectify.below_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.below_iff

/--
info: 'LeanCH.DirectCapstone.Rectify.mem_reach' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.mem_reach

/--
info: 'LeanCH.DirectCapstone.Rectify.reach_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.reach_row

/--
info: 'LeanCH.DirectCapstone.Rectify.avoided' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.avoided

/--
info: 'LeanCH.DirectCapstone.Rectify.Pack.expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.Pack.expand

/--
info: 'LeanCH.DirectCapstone.Rectify.of_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.of_expansion

/--
info: 'LeanCH.DirectCapstone.Rectify.Expansion.row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.Expansion.row

/--
info: 'LeanCH.DirectCapstone.Rectify.shifted_children' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.shifted_children

/--
info: 'LeanCH.DirectCapstone.Rectify.skew_children' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.skew_children

/--
info: 'LeanCH.DirectCapstone.Rectify.outside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.outside

/--
info: 'LeanCH.DirectCapstone.Rectify.weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.weighted

/--
info: 'LeanCH.DirectCapstone.Rectify.balls_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.balls_iff

/--
info: 'LeanCH.DirectCapstone.Rectify.all_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.all_iff

/--
info: 'LeanCH.DirectCapstone.literal_CH_iff_rectangles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_iff_rectangles

/--
info: 'LeanCH.DirectCapstone.literal_CH_iff_completed_balls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_iff_completed_balls

/--
info: 'LeanCH.DirectCapstone.Rectify.project' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.project

/--
info: 'LeanCH.DirectCapstone.Rectify.expose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.expose

/--
info: 'LeanCH.DirectCapstone.Rectify.unit_exposure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Rectify.unit_exposure

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Prices.mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Prices.mass

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Prices.mix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Prices.mix

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.clip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.clip

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Prices.positive_part' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Prices.positive_part

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Prices.singular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Prices.singular

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Prices.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Prices.recover

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Prices.level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Prices.level

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.blend_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.blend_apply

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.blend_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.blend_row

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Prices.blend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Prices.blend

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.crossing

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Keeps.pay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Keeps.pay

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.recover_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.recover_joint

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.joint_of_singular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.joint_of_singular

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.child_blend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.child_blend

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.joint_of_crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.joint_of_crossing

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.paid_singular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.paid_singular

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.paid_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.paid_det

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.paid_minor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.paid_minor

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.interpolate_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.interpolate_positive

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Paid.minor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Paid.minor

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.paid_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.paid_iff

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.pad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.pad

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.exists_cards' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.exists_cards

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Cards.off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Cards.off

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Cards.full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Cards.full

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.errors_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.errors_apply

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.errors_pay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.errors_pay

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Cards.of_minor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Cards.of_minor

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Cards.of_shifted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Cards.of_shifted

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Cards.iff_minor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Cards.iff_minor

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Cards.sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Cards.sign

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Cards.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Cards.cross

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Cards.of_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Cards.of_level

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Cards.forced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Cards.forced

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Through.step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Through.step

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Step.below' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Step.below

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.through_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.through_iff

/--
info: 'LeanCH.DirectCapstone.literal_CH_iff_deletion_minors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_iff_deletion_minors

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_deletion_minors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_deletion_minors

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.BasisRows.mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.BasisRows.mass

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.evaluate_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.evaluate_rows

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.BasisRows.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.BasisRows.nonneg

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.BasisRows.unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.BasisRows.unit

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.BasisRows.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.BasisRows.transfer

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.transfer_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.transfer_test

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Reflects.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Reflects.lower

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.forced_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.forced_row

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.opposite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.opposite

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Reflected.bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Reflected.bounded

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.simultaneous_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.simultaneous_loss

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.ReflectionThrough.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.ReflectionThrough.excludes

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_deletion_reflection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_deletion_reflection

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Safe.price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Safe.price

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.child_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.child_price

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.gap_load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.gap_load

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Pays.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Pays.lower

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Safe.pays' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Safe.pays

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.PaidInterval.bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.PaidInterval.bounded

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Safe.payment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Safe.payment

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.live_many' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.live_many

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.PaymentThrough.safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.PaymentThrough.safe

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.payment_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.payment_iff

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.PaymentThrough.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.PaymentThrough.excludes

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_nonedge_payments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_nonedge_payments

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.ThreeTests.at_parameter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.ThreeTests.at_parameter

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.symPart_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.symPart_eq

/--
info: 'LeanCH.DirectCapstone.DeletionFrame.Affine.interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DeletionFrame.Affine.interval

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_affine_payments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_affine_payments

/--
info: 'LeanCH.DirectCapstone.RowProduct.isolate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowProduct.isolate

/--
info: 'LeanCH.DirectCapstone.RowProduct.Isolated.wins' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowProduct.Isolated.wins

/--
info: 'LeanCH.DirectCapstone.RowProduct.Test.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowProduct.Test.excludes

/--
info: 'LeanCH.DirectCapstone.RowProduct.through_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowProduct.through_iff

/--
info: 'LeanCH.DirectCapstone.RowProduct.Through.switch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowProduct.Through.switch

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_row_products' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_row_products

/--
info: 'LeanCH.DirectCapstone.RowProduct.Bound.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowProduct.Bound.excludes

/--
info: 'LeanCH.DirectCapstone.RowProduct.test_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowProduct.test_of_bounds

/--
info: 'LeanCH.DirectCapstone.RowProduct.Certificate.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowProduct.Certificate.bound

/--
info: 'LeanCH.DirectCapstone.RowProduct.Certificate.test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowProduct.Certificate.test

/--
info: 'LeanCH.DirectCapstone.RowProduct.child' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowProduct.child

/--
info: 'LeanCH.DirectCapstone.RowProduct.prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowProduct.prime

/--
info: 'LeanCH.DirectCapstone.RowProduct.strong' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowProduct.strong

/--
info: 'LeanCH.DirectCapstone.RowProduct.Strict.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowProduct.Strict.excludes

/--
info: 'LeanCH.DirectCapstone.RowProduct.prime_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowProduct.prime_iff

/--
info: 'LeanCH.DirectCapstone.RowProduct.route' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowProduct.route

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_product_certificates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_product_certificates

/--
info: 'LeanCH.DirectCapstone.RowSplit.unsplit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.unsplit

/--
info: 'LeanCH.DirectCapstone.RowSplit.response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.response

/--
info: 'LeanCH.DirectCapstone.RowSplit.Lift.enlarge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.Lift.enlarge

/--
info: 'LeanCH.DirectCapstone.RowSplit.Lift.failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.Lift.failure

/--
info: 'LeanCH.DirectCapstone.RowSplit.AllPivots.eliminates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.AllPivots.eliminates

/--
info: 'LeanCH.DirectCapstone.RowSplit.Eliminates.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.Eliminates.excludes

/--
info: 'LeanCH.DirectCapstone.RowSplit.Eliminates.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.Eliminates.mono

/--
info: 'LeanCH.DirectCapstone.RowSplit.through' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.through

/--
info: 'LeanCH.DirectCapstone.RowSplit.exact_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.exact_iff

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_row_splits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_row_splits

/--
info: 'LeanCH.DirectCapstone.RowSplit.Scores.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.Scores.excludes

/--
info: 'LeanCH.DirectCapstone.RowSplit.Scored.all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.Scored.all

/--
info: 'LeanCH.DirectCapstone.RowSplit.Scored.or_route' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.Scored.or_route

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_split_scores' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_split_scores

/--
info: 'LeanCH.DirectCapstone.RowSplit.atom_shares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.atom_shares

/--
info: 'LeanCH.DirectCapstone.RowSplit.core_play' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.core_play

/--
info: 'LeanCH.DirectCapstone.RowSplit.Slice.combine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.Slice.combine

/--
info: 'LeanCH.DirectCapstone.RowSplit.Choice.combine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.Choice.combine

/--
info: 'LeanCH.DirectCapstone.RowSplit.Play.combine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.Play.combine

/--
info: 'LeanCH.DirectCapstone.RowSplit.all_rates_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.all_rates_iff

/--
info: 'LeanCH.DirectCapstone.RowSplit.Slice.cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.Slice.cone

/--
info: 'LeanCH.DirectCapstone.RowSplit.Play.lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.Play.lift

/--
info: 'LeanCH.DirectCapstone.RowSplit.Shared.at_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.Shared.at_rate

/--
info: 'LeanCH.DirectCapstone.RowSplit.shared_of_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.shared_of_core

/--
info: 'LeanCH.DirectCapstone.RowSplit.Quota.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.Quota.bound

/--
info: 'LeanCH.DirectCapstone.RowSplit.quota_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.quota_collision

/--
info: 'LeanCH.DirectCapstone.RowSplit.AllPivots.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.AllPivots.uniform

/--
info: 'LeanCH.DirectCapstone.RowSplit.Eliminates.removes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.Eliminates.removes

/--
info: 'LeanCH.DirectCapstone.RowSplit.Uniform.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.Uniform.excludes

/--
info: 'LeanCH.DirectCapstone.RowSplit.Removes.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.Removes.excludes

/--
info: 'LeanCH.DirectCapstone.RowSplit.uniform_through' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.uniform_through

/--
info: 'LeanCH.DirectCapstone.RowSplit.uniform_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.uniform_iff

/--
info: 'LeanCH.DirectCapstone.RowSplit.rate_switch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowSplit.rate_switch

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_shared_rates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_shared_rates

/--
info: 'LeanCH.DirectCapstone.RowChoice.Core.support_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Core.support_at

/--
info: 'LeanCH.DirectCapstone.RowChoice.Core.nonneg_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Core.nonneg_at

/--
info: 'LeanCH.DirectCapstone.RowChoice.Core.unit_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Core.unit_at

/--
info: 'LeanCH.DirectCapstone.RowChoice.Core.solve_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowChoice.Core.solve_at

/--
info: 'LeanCH.DirectCapstone.RowTop.greatest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowTop.greatest

/--
info: 'LeanCH.DirectCapstone.RowTop.signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowTop.signed

/--
info: 'LeanCH.DirectCapstone.RowTop.Discount.no_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowTop.Discount.no_top

/--
info: 'LeanCH.DirectCapstone.RowTop.Discount.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowTop.Discount.excludes

/--
info: 'LeanCH.DirectCapstone.RowTop.top_switch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowTop.top_switch

/--
info: 'LeanCH.DirectCapstone.RowTop.top_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowTop.top_iff

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_row_discounts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_row_discounts

/--
info: 'LeanCH.DirectCapstone.RowTop.not_discount_of_splits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowTop.not_discount_of_splits

/--
info: 'LeanCH.DirectCapstone.RowTop.Counter.not_through' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowTop.Counter.not_through

/--
info: 'LeanCH.DirectCapstone.RowTop.Counter.repaired' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowTop.Counter.repaired

/--
info: 'LeanCH.DirectCapstone.RowTop.Squares.no_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowTop.Squares.no_top

/--
info: 'LeanCH.DirectCapstone.RowTop.Comparison.squares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowTop.Comparison.squares

/--
info: 'LeanCH.DirectCapstone.RowTop.comparison_of_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowTop.comparison_of_normal

/--
info: 'LeanCH.DirectCapstone.RowTop.comparison_of_translations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowTop.comparison_of_translations

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_row_squares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_row_squares

/--
info: 'LeanCH.DirectCapstone.RowTop.attained' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowTop.attained

/--
info: 'LeanCH.DirectCapstone.RowTop.spike' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowTop.spike

/--
info: 'LeanCH.DirectCapstone.RowTop.peak' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowTop.peak

/--
info: 'LeanCH.DirectCapstone.RowTop.Separation.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowTop.Separation.excludes

/--
info: 'LeanCH.DirectCapstone.RowTop.PeakCertificate.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RowTop.PeakCertificate.excludes

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_peak_certificates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_peak_certificates

/--
info: 'LeanCH.DirectCapstone.Charge.Balance.test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Charge.Balance.test

/--
info: 'LeanCH.DirectCapstone.Charge.Test.distribution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Charge.Test.distribution

/--
info: 'LeanCH.DirectCapstone.Charge.Test.balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Charge.Test.balance

/--
info: 'LeanCH.DirectCapstone.Charge.balance_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Charge.balance_iff

/--
info: 'LeanCH.DirectCapstone.Charge.Test.escape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Charge.Test.escape

/--
info: 'LeanCH.DirectCapstone.Charge.Balance.escape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Charge.Balance.escape

/--
info: 'LeanCH.DirectCapstone.Charge.Escape.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Charge.Escape.excludes

/--
info: 'LeanCH.DirectCapstone.Charge.Through.paid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Charge.Through.paid

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_charge

/--
info: 'LeanCH.DirectCapstone.PathPrune.Separation.prices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Separation.prices

/--
info: 'LeanCH.DirectCapstone.PathPrune.Separation.area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Separation.area

/--
info: 'LeanCH.DirectCapstone.PathPrune.Separation.traps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Separation.traps

/--
info: 'LeanCH.DirectCapstone.PathPrune.Separation.pivot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Separation.pivot

/--
info: 'LeanCH.DirectCapstone.PathPrune.Separation.average_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Separation.average_size

/--
info: 'LeanCH.DirectCapstone.PathPrune.Separation.first_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Separation.first_level

/--
info: 'LeanCH.DirectCapstone.PathPrune.Separation.gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Separation.gain

/--
info: 'LeanCH.DirectCapstone.PathPrune.Separation.exclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Separation.exclusion

/--
info: 'LeanCH.DirectCapstone.PathPrune.Separation.root_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Separation.root_exists

/--
info: 'LeanCH.DirectCapstone.PathPrune.Separation.strict_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Separation.strict_degree

/--
info: 'LeanCH.DirectCapstone.PathPrune.Separation.strict_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Separation.strict_cycle

/--
info: 'LeanCH.DirectCapstone.PathPrune.Separation.strict_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Separation.strict_weighted

/--
info: 'LeanCH.DirectCapstone.ShortArc.iterate_free' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortArc.iterate_free

/--
info: 'LeanCH.DirectCapstone.ShortArc.iterate_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortArc.iterate_out

/--
info: 'LeanCH.DirectCapstone.ShortArc.amplify' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortArc.amplify

/--
info: 'LeanCH.DirectCapstone.ShortArc.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortArc.transfer

/--
info: 'LeanCH.DirectCapstone.ShortArc.discount_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortArc.discount_iff

/--
info: 'LeanCH.DirectCapstone.ShortArc.counts_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortArc.counts_iff

/--
info: 'LeanCH.DirectCapstone.ShortArc.strict_discount' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortArc.strict_discount

/--
info: 'LeanCH.DirectCapstone.ShortArc.strict_returns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortArc.strict_returns

/--
info: 'LeanCH.DirectCapstone.ShortArc.literal_iff_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortArc.literal_iff_bound

/--
info: 'LeanCH.DirectCapstone.ShortArc.literal_iff_discount' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortArc.literal_iff_discount

/--
info: 'LeanCH.DirectCapstone.ShortArc.literal_iff_incidence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortArc.literal_iff_incidence

/--
info: 'LeanCH.DirectCapstone.ShortArc.Discount.half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortArc.Discount.half

/--
info: 'LeanCH.DirectCapstone.ShortArc.Half.degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortArc.Half.degree

/--
info: 'LeanCH.DirectCapstone.ShortArc.literal_iff_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortArc.literal_iff_half

/--
info: 'LeanCH.DirectCapstone.ShortArc.strict_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ShortArc.strict_half

/--
info: 'LeanCH.DirectCapstone.PathPrune.prune_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.prune_linked

/--
info: 'LeanCH.DirectCapstone.PathPrune.Copies.reserved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Copies.reserved

/--
info: 'LeanCH.DirectCapstone.PathPrune.reserve_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.reserve_bound

/--
info: 'LeanCH.DirectCapstone.PathPrune.Paid.backed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Paid.backed

/--
info: 'LeanCH.DirectCapstone.PathPrune.Backed.wins' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Backed.wins

/--
info: 'LeanCH.DirectCapstone.PathPrune.Wins.small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Wins.small

/--
info: 'LeanCH.DirectCapstone.PathPrune.force_reply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.force_reply

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_path_contest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_path_contest

/--
info: 'LeanCH.DirectCapstone.Wheel.Hits.thin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Hits.thin

/--
info: 'LeanCH.DirectCapstone.Wheel.Hits.acyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Hits.acyclic

/--
info: 'LeanCH.DirectCapstone.Wheel.Thin.local_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Thin.local_price

/--
info: 'LeanCH.DirectCapstone.Wheel.Thin.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Thin.pressure

/--
info: 'LeanCH.DirectCapstone.Wheel.Thin.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Thin.bound

/--
info: 'LeanCH.DirectCapstone.Wheel.Hits.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Hits.bound

/--
info: 'LeanCH.DirectCapstone.Wheel.Hits.many' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Hits.many

/--
info: 'LeanCH.DirectCapstone.Wheel.short_rim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.short_rim

/--
info: 'LeanCH.DirectCapstone.Wheel.positive_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.positive_margin

/--
info: 'LeanCH.DirectCapstone.Wheel.resilient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.resilient

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_wheel_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_wheel_margin

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_no_short_rim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_no_short_rim

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_few_rim_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_few_rim_hits

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_short_rim_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_short_rim_hits

/--
info: 'LeanCH.DirectCapstone.Wheel.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.cross

/--
info: 'LeanCH.DirectCapstone.Wheel.Hits.smaller' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Hits.smaller

/--
info: 'LeanCH.DirectCapstone.Wheel.extract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.extract

/--
info: 'LeanCH.DirectCapstone.Wheel.Hits.smaller_set' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Hits.smaller_set

/--
info: 'LeanCH.DirectCapstone.Wheel.two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.two

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_intersecting_rims' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_intersecting_rims

/--
info: 'LeanCH.DirectCapstone.Wheel.ball_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.ball_bound

/--
info: 'LeanCH.DirectCapstone.Wheel.cluster_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.cluster_bound

/--
info: 'LeanCH.DirectCapstone.Wheel.rim_of_sinkless' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.rim_of_sinkless

/--
info: 'LeanCH.DirectCapstone.Wheel.sparse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.sparse

/--
info: 'LeanCH.DirectCapstone.Wheel.color_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.color_test

/--
info: 'LeanCH.DirectCapstone.Wheel.row_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.row_bounds

/--
info: 'LeanCH.DirectCapstone.Wheel.low_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.low_count

/--
info: 'LeanCH.DirectCapstone.Wheel.loss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.loss

/--
info: 'LeanCH.DirectCapstone.Wheel.Shortfall.rim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Shortfall.rim

/--
info: 'LeanCH.DirectCapstone.Wheel.Shortfall.near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Shortfall.near

/--
info: 'LeanCH.DirectCapstone.Wheel.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.cover

/--
info: 'LeanCH.DirectCapstone.Wheel.small_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.small_cover

/--
info: 'LeanCH.DirectCapstone.Wheel.chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.chain

/--
info: 'LeanCH.DirectCapstone.Wheel.region' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.region

/--
info: 'LeanCH.DirectCapstone.Wheel.scales' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.scales

/--
info: 'LeanCH.DirectCapstone.Wheel.many' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.many

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_few_disjoint_rims' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_few_disjoint_rims

/--
info: 'LeanCH.DirectCapstone.RankOrder.ordered_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.ordered_sum

/--
info: 'LeanCH.DirectCapstone.RankOrder.incoming_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.incoming_bound

/--
info: 'LeanCH.DirectCapstone.RankOrder.partition_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.partition_bound

/--
info: 'LeanCH.DirectCapstone.RankOrder.peel_of_girth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.peel_of_girth

/--
info: 'LeanCH.DirectCapstone.RankOrder.uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.uniform_bound

/--
info: 'LeanCH.DirectCapstone.RankOrder.core_after_sparse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.core_after_sparse

/--
info: 'LeanCH.DirectCapstone.RankOrder.short_after_sparse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.short_after_sparse

/--
info: 'LeanCH.DirectCapstone.RankOrder.after_feedback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.after_feedback

/--
info: 'LeanCH.DirectCapstone.RankOrder.short_after_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.short_after_independent

/--
info: 'LeanCH.DirectCapstone.RankOrder.short_after_more' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.short_after_more

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_rank_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_rank_cost

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_sparse_feedback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_sparse_feedback

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_sparse_short_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_sparse_short_hits

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_independent_short_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_independent_short_hits

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_sparse_hits_extra' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_sparse_hits_extra

/--
info: 'LeanCH.DirectCapstone.RankOrder.charge_erase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.charge_erase

/--
info: 'LeanCH.DirectCapstone.RankOrder.weighted_choice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.weighted_choice

/--
info: 'LeanCH.DirectCapstone.RankOrder.energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.energy

/--
info: 'LeanCH.DirectCapstone.RankOrder.select_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.select_three

/--
info: 'LeanCH.DirectCapstone.RankOrder.select_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.select_one

/--
info: 'LeanCH.DirectCapstone.RankOrder.outside_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.outside_row

/--
info: 'LeanCH.DirectCapstone.RankOrder.dense_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.dense_bound

/--
info: 'LeanCH.DirectCapstone.RankOrder.dense_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.dense_excess

/--
info: 'LeanCH.DirectCapstone.RankOrder.force' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.force

/--
info: 'LeanCH.DirectCapstone.RankOrder.force_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.force_core

/--
info: 'LeanCH.DirectCapstone.RankOrder.limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.limit

/--
info: 'LeanCH.DirectCapstone.RankOrder.rim_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.rim_limit

/--
info: 'LeanCH.DirectCapstone.RankOrder.feedback_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.feedback_limit

/--
info: 'LeanCH.DirectCapstone.RankOrder.feedback_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.feedback_window

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_dense_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_dense_subset

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_dense_rim_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_dense_rim_cut

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_dense_feedback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_dense_feedback

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_tournament_feedback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_tournament_feedback

/--
info: 'LeanCH.DirectCapstone.RankOrder.Peel.front' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.Peel.front

/--
info: 'LeanCH.DirectCapstone.RankOrder.tier_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.tier_closed

/--
info: 'LeanCH.DirectCapstone.RankOrder.tier_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.tier_bound

/--
info: 'LeanCH.DirectCapstone.RankOrder.tier_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.tier_sum

/--
info: 'LeanCH.DirectCapstone.RankOrder.tier_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.tier_budget

/--
info: 'LeanCH.DirectCapstone.RankOrder.acyclic_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.acyclic_budget

/--
info: 'LeanCH.DirectCapstone.RankOrder.leak_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.leak_sum

/--
info: 'LeanCH.DirectCapstone.RankOrder.sink_toll' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.sink_toll

/--
info: 'LeanCH.DirectCapstone.RankOrder.group_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.group_cut

/--
info: 'LeanCH.DirectCapstone.RankOrder.profile_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.profile_budget

/--
info: 'LeanCH.DirectCapstone.RankOrder.entered_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.entered_budget

/--
info: 'LeanCH.DirectCapstone.RankOrder.strong_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.strong_budget

/--
info: 'LeanCH.DirectCapstone.RankOrder.in_shell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.in_shell

/--
info: 'LeanCH.DirectCapstone.RankOrder.shell_fee' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.shell_fee

/--
info: 'LeanCH.DirectCapstone.RankOrder.shell_lost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.shell_lost

/--
info: 'LeanCH.DirectCapstone.RankOrder.shell_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.shell_cycle

/--
info: 'LeanCH.DirectCapstone.RankOrder.terminal_shell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.terminal_shell

/--
info: 'LeanCH.DirectCapstone.RankOrder.strong_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.strong_cut

/--
info: 'LeanCH.DirectCapstone.RankOrder.strong_small_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.RankOrder.strong_small_cut

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_group_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_group_cut

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_strong_group_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_strong_group_cut

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_acyclic_shell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_acyclic_shell

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_terminal_group' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_terminal_group

/--
info: 'LeanCH.DirectCapstone.Forks.rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.rot

/--
info: 'LeanCH.DirectCapstone.Forks.tri_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.tri_count

/--
info: 'LeanCH.DirectCapstone.Forks.fork_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.fork_count

/--
info: 'LeanCH.DirectCapstone.Forks.three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.three

/--
info: 'LeanCH.DirectCapstone.Forks.identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.identity

/--
info: 'LeanCH.DirectCapstone.Forks.formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.formula

/--
info: 'LeanCH.DirectCapstone.Forks.regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.regular

/--
info: 'LeanCH.DirectCapstone.Forks.choice_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.choice_one

/--
info: 'LeanCH.DirectCapstone.Forks.choice_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.choice_zero

/--
info: 'LeanCH.DirectCapstone.Forks.capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.capacity

/--
info: 'LeanCH.DirectCapstone.Forks.allocation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.allocation

/--
info: 'LeanCH.DirectCapstone.Forks.extra_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.extra_rot

/--
info: 'LeanCH.DirectCapstone.Forks.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.cover

/--
info: 'LeanCH.DirectCapstone.Forks.extension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.extension

/--
info: 'LeanCH.DirectCapstone.Forks.needed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.needed

/--
info: 'LeanCH.DirectCapstone.Forks.basic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.basic

/--
info: 'LeanCH.DirectCapstone.Forks.orders' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.orders

/--
info: 'LeanCH.DirectCapstone.Forks.regular_rich' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.regular_rich

/--
info: 'LeanCH.DirectCapstone.Forks.regular_twice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.regular_twice

/--
info: 'LeanCH.DirectCapstone.Forks.balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.balance

/--
info: 'LeanCH.DirectCapstone.Forks.richness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.richness

/--
info: 'LeanCH.DirectCapstone.Forks.zero_of_noFour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.zero_of_noFour

/--
info: 'LeanCH.DirectCapstone.Forks.independent_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.independent_four

/--
info: 'LeanCH.DirectCapstone.Forks.exclude' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.exclude

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_few_extendible_triples' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_few_extendible_triples

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_no_four_surplus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_no_four_surplus

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_regular_no_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_regular_no_four

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_trim_few_extensions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_trim_few_extensions

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_few_double_extensions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_few_double_extensions

/--
info: 'LeanCH.DirectCapstone.Forks.coins_cap' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.coins_cap

/--
info: 'LeanCH.DirectCapstone.Forks.paid_in_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.paid_in_full

/--
info: 'LeanCH.DirectCapstone.Forks.total_payment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.total_payment

/--
info: 'LeanCH.DirectCapstone.Forks.gapsOne.subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.gapsOne.subset

/--
info: 'LeanCH.DirectCapstone.Forks.low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.low

/--
info: 'LeanCH.DirectCapstone.Forks.follow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.follow

/--
info: 'LeanCH.DirectCapstone.Forks.four_low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.four_low

/--
info: 'LeanCH.DirectCapstone.Forks.two_more' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.two_more

/--
info: 'LeanCH.DirectCapstone.Forks.spare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.spare

/--
info: 'LeanCH.DirectCapstone.Forks.Fits.bill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.Fits.bill

/--
info: 'LeanCH.DirectCapstone.Forks.Fits.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.Fits.bound

/--
info: 'LeanCH.DirectCapstone.Forks.Fits.exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.Fits.exact

/--
info: 'LeanCH.DirectCapstone.Forks.keep_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.keep_fits

/--
info: 'LeanCH.DirectCapstone.Forks.keep_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.keep_eq

/--
info: 'LeanCH.DirectCapstone.Forks.debt_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.debt_bound

/--
info: 'LeanCH.DirectCapstone.Forks.double_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.double_bound

/--
info: 'LeanCH.DirectCapstone.Forks.regular_double' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.regular_double

/--
info: 'LeanCH.DirectCapstone.Forks.local_debt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.local_debt

/--
info: 'LeanCH.DirectCapstone.Forks.UniqueExtension.localTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.UniqueExtension.localTest

/--
info: 'LeanCH.DirectCapstone.Forks.overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.overlap

/--
info: 'LeanCH.DirectCapstone.Forks.overdrawn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.overdrawn

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_unique_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_unique_extension

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_quarter_local' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_quarter_local

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_quarter_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_quarter_bound

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_quarter_debt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_quarter_debt

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_quarter_trim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_quarter_trim

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_quarter_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_quarter_cover

/--
info: 'LeanCH.DirectCapstone.Forks.credit_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.credit_sum

/--
info: 'LeanCH.DirectCapstone.Forks.total_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.total_margin

/--
info: 'LeanCH.DirectCapstone.Forks.room_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.room_le

/--
info: 'LeanCH.DirectCapstone.Forks.global_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.global_bound

/--
info: 'LeanCH.DirectCapstone.Forks.regular_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.regular_bound

/--
info: 'LeanCH.DirectCapstone.Forks.unbalanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.unbalanced

/--
info: 'LeanCH.DirectCapstone.Forks.regular_unbalanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.regular_unbalanced

/--
info: 'LeanCH.DirectCapstone.Forks.side_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Forks.side_iff

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_even_sides' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_even_sides

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_pool_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_pool_balance

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_pool_trim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_pool_trim

/--
info: 'LeanCH.DirectCapstone.PathPrune.Duplex.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Duplex.transfer

/--
info: 'LeanCH.DirectCapstone.PathPrune.Duplex.opposite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Duplex.opposite

/--
info: 'LeanCH.DirectCapstone.PathPrune.Duplex.product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Duplex.product

/--
info: 'LeanCH.DirectCapstone.PathPrune.Duplex.low_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Duplex.low_product

/--
info: 'LeanCH.DirectCapstone.PathPrune.Duplex.supply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Duplex.supply

/--
info: 'LeanCH.DirectCapstone.PathPrune.Duplex.totals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Duplex.totals

/--
info: 'LeanCH.DirectCapstone.PathPrune.Duplex.small_child' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Duplex.small_child

/--
info: 'LeanCH.DirectCapstone.PathPrune.Duplex.demand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Duplex.demand

/--
info: 'LeanCH.DirectCapstone.PathPrune.Duplex.collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Duplex.collision

/--
info: 'LeanCH.DirectCapstone.PathPrune.Duplex.gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Duplex.gain

/--
info: 'LeanCH.DirectCapstone.PathPrune.Duplex.degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Duplex.degree

/--
info: 'LeanCH.DirectCapstone.PathPrune.Duplex.weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Duplex.weighted

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_duplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_duplex

/--
info: 'LeanCH.DirectCapstone.PathPrune.Duplex.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Duplex.pressure

/--
info: 'LeanCH.DirectCapstone.PathPrune.Duplex.exceptional_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Duplex.exceptional_small

/--
info: 'LeanCH.DirectCapstone.PathPrune.Duplex.cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Duplex.cap

/--
info: 'LeanCH.DirectCapstone.PathPrune.Duplex.gain_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Duplex.gain_cap

/--
info: 'LeanCH.DirectCapstone.PathPrune.Duplex.degree_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Duplex.degree_cap

/--
info: 'LeanCH.DirectCapstone.PathPrune.Duplex.weighted_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Duplex.weighted_cap

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_duplex_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_duplex_cap

/--
info: 'LeanCH.DirectCapstone.reciprocal_hinge_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.reciprocal_hinge_le

/--
info: 'LeanCH.DirectCapstone.price_min_spread_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.price_min_spread_floor

/--
info: 'LeanCH.DirectCapstone.doublyCheap_arc_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.doublyCheap_arc_floor

/--
info: 'LeanCH.DirectCapstone.doublyCheap_twoEqualizer_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.doublyCheap_twoEqualizer_floor

/--
info: 'LeanCH.DirectCapstone.doublyCheap_mass_gt_three_W' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.doublyCheap_mass_gt_three_W

/--
info: 'LeanCH.DirectCapstone.exists_doublyCheap_arc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_doublyCheap_arc

/--
info: 'LeanCH.DirectCapstone.straddle_obstruction_with_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.straddle_obstruction_with_floor

/--
info: 'LeanCH.DirectCapstone.no_monotone_row_cutPrices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.no_monotone_row_cutPrices

/--
info: 'LeanCH.DirectCapstone.twoEqualizer_seymourFisher_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.twoEqualizer_seymourFisher_gap

/--
info: 'LeanCH.DirectCapstone.twoEqualizer_l1_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.twoEqualizer_l1_ge_two

/--
info: 'LeanCH.DirectCapstone.no_selfDual_shiftEqualizer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.no_selfDual_shiftEqualizer

/--
info: 'LeanCH.DirectCapstone.cheapSet_saturation_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.cheapSet_saturation_identity

/--
info: 'LeanCH.DirectCapstone.cheapSet_saturation_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.cheapSet_saturation_bound

/--
info: 'LeanCH.DirectCapstone.cheapSet_inN_avoids_twoStep' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.cheapSet_inN_avoids_twoStep

/--
info: 'LeanCH.DirectCapstone.skew30_isQFree3' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.skew30_isQFree3

/--
info: 'LeanCH.DirectCapstone.skew30_shortReturnComplete3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.skew30_shortReturnComplete3

/--
info: 'LeanCH.DirectCapstone.pencilMat_zero_isUnit_of_card_mod_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.pencilMat_zero_isUnit_of_card_mod_three

/--
info: 'LeanCH.DirectCapstone.exists_skewCrossing_s1_n30' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_skewCrossing_s1_n30

/--
info: 'LeanCH.DirectCapstone.pencil_transpose_null_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.pencil_transpose_null_eq

/--
info: 'LeanCH.DirectCapstone.skew_live_forces_neg_Ku' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.skew_live_forces_neg_Ku

/--
info: 'LeanCH.DirectCapstone.skew_live_forces_neg_vK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.skew_live_forces_neg_vK

/--
info: 'LeanCH.DirectCapstone.pencil_inv_seymour_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.pencil_inv_seymour_ge

/--
info: 'LeanCH.DirectCapstone.pencil_mass_pole_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.pencil_mass_pole_floor

/--
info: 'LeanCH.DirectCapstone.shiftInv_seymour_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.shiftInv_seymour_ge_two

/--
info: 'LeanCH.DirectCapstone.shiftInv_sub_two_in_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.shiftInv_sub_two_in_cone

/--
info: 'LeanCH.DirectCapstone.twoEqualizer_seymour_gap_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.twoEqualizer_seymour_gap_three

/--
info: 'LeanCH.DirectCapstone.seymour_mass_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.seymour_mass_floor

/--
info: 'LeanCH.DirectCapstone.shiftEqualizer_outExcess_mass_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.shiftEqualizer_outExcess_mass_ge_one

/--
info: 'LeanCH.DirectCapstone.strictE_kills_live_pencil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.strictE_kills_live_pencil

/--
info: 'LeanCH.DirectCapstone.strictE_oneWayCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.strictE_oneWayCut

/--
info: 'LeanCH.DirectCapstone.strictE_of_arcSub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.strictE_of_arcSub

/--
info: 'LeanCH.DirectCapstone.strictE_subst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.strictE_subst

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_strictE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_strictE

/--
info: 'LeanCH.DirectCapstone.nonEdgeShift_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.nonEdgeShift_isUnit

/--
info: 'LeanCH.DirectCapstone.pair_sym_skew_system' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.pair_sym_skew_system

/--
info: 'LeanCH.DirectCapstone.pair_T_orth_and_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.pair_T_orth_and_energy

/--
info: 'LeanCH.DirectCapstone.stationary_isotropic_plane' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.stationary_isotropic_plane

/--
info: 'LeanCH.DirectCapstone.stationary_boundary_isotropic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.stationary_boundary_isotropic

/--
info: 'LeanCH.DirectCapstone.pair_skew_entry_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.pair_skew_entry_bound

/--
info: 'LeanCH.DirectCapstone.pair_seymour_sign_coincidence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.pair_seymour_sign_coincidence

/--
info: 'LeanCH.DirectCapstone.arc_diff_nine_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.arc_diff_nine_cell

/--
info: 'LeanCH.DirectCapstone.arc_diff_le_nonedge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.arc_diff_le_nonedge

/--
info: 'LeanCH.DirectCapstone.arc_diff_avg_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.arc_diff_avg_identity

/--
info: 'LeanCH.DirectCapstone.global_nonedge_l2_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.global_nonedge_l2_budget

/--
info: 'LeanCH.DirectCapstone.outN_sub_floor_and_l2_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.outN_sub_floor_and_l2_bound

/--
info: 'LeanCH.DirectCapstone.oneSidedMerge_isQFree3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.oneSidedMerge_isQFree3

/--
info: 'LeanCH.DirectCapstone.shift_pos_mod3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.shift_pos_mod3

/--
info: 'LeanCH.DirectCapstone.zero_merge_max_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.zero_merge_max_bound

/--
info: 'LeanCH.DirectCapstone.zero_pair_strict_incomparable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.zero_pair_strict_incomparable

/--
info: 'LeanCH.DirectCapstone.rigidBelow_no_oneSided_twins' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.rigidBelow_no_oneSided_twins

/--
info: 'LeanCH.DirectCapstone.rigidBelow_neighborhood_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.rigidBelow_neighborhood_floors

/--
info: 'LeanCH.DirectCapstone.inverseMass_mirror_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.inverseMass_mirror_symm

/--
info: 'LeanCH.DirectCapstone.joint_implies_inverse_symmetry_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.joint_implies_inverse_symmetry_zero

/--
info: 'LeanCH.DirectCapstone.core_dual_block_identities' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.core_dual_block_identities

/--
info: 'LeanCH.DirectCapstone.core_exists_pureT_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.core_exists_pureT_dual

/--
info: 'LeanCH.DirectCapstone.Tangent.Pair.perturb_single_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.Pair.perturb_single_neg

/--
info: 'LeanCH.DirectCapstone.Tangent.Pair.no_nonzero_base_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.Pair.no_nonzero_base_zero

/--
info: 'LeanCH.DirectCapstone.Tangent.necessary_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.necessary_interior

/--
info: 'LeanCH.DirectCapstone.Tangent.InverseTestOpen.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.InverseTestOpen.excludes

/--
info: 'LeanCH.DirectCapstone.Tangent.CriticalAll.no_interior_boundary_null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.CriticalAll.no_interior_boundary_null

/--
info: 'LeanCH.DirectCapstone.Tangent.CriticalAll.no_interior_boundary_null_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.CriticalAll.no_interior_boundary_null_left

/--
info: 'LeanCH.DirectCapstone.Tangent.CriticalAll.no_boundary_superharmonic_above' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.CriticalAll.no_boundary_superharmonic_above

/--
info: 'LeanCH.DirectCapstone.Tangent.CriticalAll.det_pencil_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.CriticalAll.det_pencil_ne_zero

/--
info: 'LeanCH.DirectCapstone.Tangent.CriticalAll.no_vertex_deletion_superharmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Tangent.CriticalAll.no_vertex_deletion_superharmonic

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_inverse_symmetry_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_inverse_symmetry_open

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_quadHinge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_quadHinge

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_levelBiSeymour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_levelBiSeymour

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_levelBiSeymourStrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_levelBiSeymourStrict

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_farkasDual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_farkasDual

/--
info: 'LeanCH.DirectCapstone.quadHinge_of_hingeCH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.quadHinge_of_hingeCH

/--
info: 'LeanCH.DirectCapstone.quadHinge_of_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.quadHinge_of_cut

/--
info: 'LeanCH.DirectCapstone.quadHinge_subst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.quadHinge_subst

/--
info: 'LeanCH.DirectCapstone.quadHinge_oneWayCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.quadHinge_oneWayCut

/--
info: 'LeanCH.DirectCapstone.quadHinge_of_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.quadHinge_of_acyclic

/--
info: 'LeanCH.DirectCapstone.levelBiSeymourAlpha_of_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.levelBiSeymourAlpha_of_acyclic

/--
info: 'LeanCH.DirectCapstone.levelBiSeymourStrict_of_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.levelBiSeymourStrict_of_acyclic

/--
info: 'LeanCH.DirectCapstone.levelBiSeymourAlpha_of_monotoneBiSeymour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.levelBiSeymourAlpha_of_monotoneBiSeymour

/--
info: 'LeanCH.DirectCapstone.monotoneBiSeymour_of_farkasDual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.monotoneBiSeymour_of_farkasDual

/--
info: 'LeanCH.DirectCapstone.quadHinge_biSeymour_master_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.quadHinge_biSeymour_master_le

/--
info: 'LeanCH.DirectCapstone.quadHinge_nonEdge_conservation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.quadHinge_nonEdge_conservation

/--
info: 'LeanCH.DirectCapstone.quadHinge_min_kkt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.quadHinge_min_kkt

/--
info: 'LeanCH.DirectCapstone.quadHinge_of_levelBiSeymour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.quadHinge_of_levelBiSeymour

/--
info: 'LeanCH.DirectCapstone.levelBiSeymourStrict_of_biSeymourPack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.levelBiSeymourStrict_of_biSeymourPack

/--
info: 'LeanCH.DirectCapstone.literal_CH_fixedQ_of_quadHinge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_fixedQ_of_quadHinge

/--
info: 'LeanCH.DirectCapstone.biSeymour3Free_nat_of_unweighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.biSeymour3Free_nat_of_unweighted

/--
info: 'LeanCH.DirectCapstone.biSeymour3Free_of_no_T_to_S' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.biSeymour3Free_of_no_T_to_S

/--
info: 'LeanCH.DirectCapstone.biSeymour3Free_of_sink_in_S' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.biSeymour3Free_of_sink_in_S

/--
info: 'LeanCH.DirectCapstone.monotoneBiSeymour_of_biSeymour3FreeUnweighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.monotoneBiSeymour_of_biSeymour3FreeUnweighted

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_biSeymour3FreeUnweighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_biSeymour3FreeUnweighted

/--
info: 'LeanCH.DirectCapstone.levelBiSeymourStrict_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.levelBiSeymourStrict_collapse

/--
info: 'LeanCH.DirectCapstone.allQ_subsetDeficit_of_arcMinimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.allQ_subsetDeficit_of_arcMinimal

/--
info: 'LeanCH.DirectCapstone.monotoneBiSeymourFarkasDual_of_cutFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.monotoneBiSeymourFarkasDual_of_cutFree

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_cutFreeBiSeymourFarkasDual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_cutFreeBiSeymourFarkasDual

/--
info: 'LeanCH.DirectCapstone.cutFreeBiSeymour_primal_of_farkasDual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.cutFreeBiSeymour_primal_of_farkasDual

/--
info: 'LeanCH.DirectCapstone.cutFreeBiSeymourFarkasDual_of_no_T_to_S' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.cutFreeBiSeymourFarkasDual_of_no_T_to_S

/--
info: 'LeanCH.DirectCapstone.cutFreeBiSeymourFarkasDual_of_no_S_to_T' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.cutFreeBiSeymourFarkasDual_of_no_S_to_T

/--
info: 'LeanCH.DirectCapstone.cutFreeBiSeymourFarkasDual_q3_of_singleton_no_nonEdge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.cutFreeBiSeymourFarkasDual_q3_of_singleton_no_nonEdge

/--
info: 'LeanCH.DirectCapstone.cutFreeBiSeymourFarkasDual_of_singleton_T_no_nonEdge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.cutFreeBiSeymourFarkasDual_of_singleton_T_no_nonEdge

/--
info: 'LeanCH.DirectCapstone.weighted_secondOutLoad_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.weighted_secondOutLoad_real

/--
info: 'LeanCH.DirectCapstone.seymourForwardDual_oriented' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.seymourForwardDual_oriented

/--
info: 'LeanCH.DirectCapstone.exists_seymourForwardDual_le_inN_of_commonOut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_seymourForwardDual_le_inN_of_commonOut

/--
info: 'LeanCH.DirectCapstone.exists_seymourForwardDual_le_inN_of_nonSink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.exists_seymourForwardDual_le_inN_of_nonSink

/--
info: 'LeanCH.DirectCapstone.noOtoISeymourDual_of_singleton_E_outToO' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.noOtoISeymourDual_of_singleton_E_outToO

/--
info: 'LeanCH.DirectCapstone.noOtoISeymourDual_of_singleton_E_of_seymour_rIx_le_rx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.noOtoISeymourDual_of_singleton_E_of_seymour_rIx_le_rx

/--
info: 'LeanCH.DirectCapstone.cutFreeBiSeymourFarkasDual_of_singleton_T_allQ_of_noOtoI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.cutFreeBiSeymourFarkasDual_of_singleton_T_allQ_of_noOtoI

/--
info: 'LeanCH.DirectCapstone.cutFreeBiSeymourFarkasDual_q3_of_singleton_T_of_noOtoI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.cutFreeBiSeymourFarkasDual_q3_of_singleton_T_of_noOtoI

/--
info: 'LeanCH.DirectCapstone.cutFreeBiSeymourFarkasDual_q3_of_singleton_T_single_nonEdge_outToO' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.cutFreeBiSeymourFarkasDual_q3_of_singleton_T_single_nonEdge_outToO

/--
info: 'LeanCH.DirectCapstone.cutFreeBiSeymourFarkasDual_of_singleton_T_sink_nonEdge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.cutFreeBiSeymourFarkasDual_of_singleton_T_sink_nonEdge

/--
info: 'LeanCH.DirectCapstone.kFoldSeymour_q2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.kFoldSeymour_q2

/--
info: 'LeanCH.DirectCapstone.literal_CH_fixedQ_of_allQFoldSeymour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_fixedQ_of_allQFoldSeymour

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_allQFoldSeymour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_allQFoldSeymour

/--
info: 'LeanCH.DirectCapstone.kFoldSeymour_natWeighted_of_unweighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.kFoldSeymour_natWeighted_of_unweighted

/--
info: 'LeanCH.DirectCapstone.kFoldSeymour_realWeighted_of_unweighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.kFoldSeymour_realWeighted_of_unweighted

/--
info: 'LeanCH.DirectCapstone.psiQ_submodular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.psiQ_submodular

/--
info: 'LeanCH.DirectCapstone.psiQ_step_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.psiQ_step_identity

/--
info: 'LeanCH.DirectCapstone.kFold_subsetDeficit_of_arcMinimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.kFold_subsetDeficit_of_arcMinimal

/--
info: 'LeanCH.DirectCapstone.kFoldSeymour_of_psiQNoStrictDrop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.kFoldSeymour_of_psiQNoStrictDrop

/--
info: 'LeanCH.DirectCapstone.literal_CH_fixedQ_of_psiQNoStrictDrop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_fixedQ_of_psiQNoStrictDrop

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_psiQNoStrictDrop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_psiQNoStrictDrop

/--
info: 'LeanCH.DirectCapstone.closedExt_base_of_twoKSubTwoFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.closedExt_base_of_twoKSubTwoFree

/--
info: 'LeanCH.DirectCapstone.residual_expand_closedExt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.residual_expand_closedExt

/--
info: 'LeanCH.DirectCapstone.tournament_pair_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.tournament_pair_bound

/--
info: 'LeanCH.DirectCapstone.tournament_multiResidual_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.tournament_multiResidual_le

/--
info: 'LeanCH.DirectCapstone.multiResidual_bcct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.multiResidual_bcct

/--
info: 'LeanCH.DirectCapstone.psiQNoStrictDrop_twoKSubTwoFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.psiQNoStrictDrop_twoKSubTwoFree

/--
info: 'LeanCH.DirectCapstone.kFoldSeymour_of_twoKSubTwoFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.kFoldSeymour_of_twoKSubTwoFree

/--
info: 'LeanCH.DirectCapstone.kFoldSeymour_realWeighted_of_twoKSubTwoFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.kFoldSeymour_realWeighted_of_twoKSubTwoFree

/--
info: 'LeanCH.DirectCapstone.order_ge_of_twoKSubTwoFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.order_ge_of_twoKSubTwoFree

/--
info: 'LeanCH.DirectCapstone.kFold_subsetDeficit_of_deletionMinimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.kFold_subsetDeficit_of_deletionMinimal

/--
info: 'LeanCH.DirectCapstone.kFoldSeymour_of_noDrop_subgraphs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.kFoldSeymour_of_noDrop_subgraphs

/--
info: 'LeanCH.DirectCapstone.residual_return_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.residual_return_eq

/--
info: 'LeanCH.DirectCapstone.tournament_pair_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.tournament_pair_radius

/--
info: 'LeanCH.DirectCapstone.tournament_multiResidual_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.tournament_multiResidual_radius

/--
info: 'LeanCH.DirectCapstone.multiResidual_bcct_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.multiResidual_bcct_radius

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.restore_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.restore_size

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.restore_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.restore_cost

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.raw_oriented' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.raw_oriented

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.steps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.steps

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.exists_best' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.exists_best

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.price

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.protect_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.protect_ext

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.unexposed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.unexposed

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.obstruction

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.price_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.price_three

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.square_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.square_bound

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.degree_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.degree_two

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.three_fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.three_fold

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.weighted_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.weighted_cost

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.priced_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.priced_degree

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.price_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.price_floor

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.fractional_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.fractional_bound

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.cover_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.cover_bound

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.no_squares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.no_squares

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_diagonal_repair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_diagonal_repair

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_square_diagonal_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_square_diagonal_cover

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_fractional_diagonals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_fractional_diagonals

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.signed_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.signed_product

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.signed_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.signed_gap

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.quote_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.quote_mass

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.quote_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.quote_test

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.quote_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.quote_pair

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.quote_bill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.quote_bill

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.pair_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.pair_flip

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.mixed_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.mixed_product

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.split_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.split_bound

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.law_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.law_exists

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.strict_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.strict_split

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.strict_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.strict_product

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.dense_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.dense_split

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.no_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.no_split

/--
info: 'LeanCH.DirectCapstone.DiagonalRepair.SplitThrough.no_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.DiagonalRepair.SplitThrough.no_shift

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_signed_score' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_signed_score

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_split_prices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_split_prices

/--
info: 'LeanCH.DirectCapstone.PriceCore.ec_layerCake_credit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PriceCore.ec_layerCake_credit

/--
info: 'LeanCH.DirectCapstone.PriceCore.ec_credit_global' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PriceCore.ec_credit_global

/--
info: 'LeanCH.DirectCapstone.PriceCore.both_quote_gt_one_forces_ce' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PriceCore.both_quote_gt_one_forces_ce

/--
info: 'LeanCH.DirectCapstone.PriceCore.cheapCore_fourFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PriceCore.cheapCore_fourFree

/--
info: 'LeanCH.DirectCapstone.PriceCore.cheapCore_threeFold_seymour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PriceCore.cheapCore_threeFold_seymour

/--
info: 'LeanCH.DirectCapstone.PriceCore.cheap_twoStep_disjoint_backHigh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PriceCore.cheap_twoStep_disjoint_backHigh

/--
info: 'LeanCH.DirectCapstone.PriceCore.weighted_snc_threeFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PriceCore.weighted_snc_threeFree

/--
info: 'LeanCH.DirectCapstone.PriceCore.weighted_CH3_of_eulerian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PriceCore.weighted_CH3_of_eulerian

/--
info: 'LeanCH.DirectCapstone.PriceCore.literal_CH3_of_eulerian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PriceCore.literal_CH3_of_eulerian

/--
info: 'LeanCH.DirectCapstone.PriceCore.weighted_CH3_of_equitable_twoBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PriceCore.weighted_CH3_of_equitable_twoBlock

/--
info: 'LeanCH.DirectCapstone.PriceCore.harmonic_laws_exist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PriceCore.harmonic_laws_exist

/--
info: 'LeanCH.DirectCapstone.PriceCore.literal_CH3_of_harmonic_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PriceCore.literal_CH3_of_harmonic_split

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_no_least3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_no_least3

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_fourFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_fourFree

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.exists_fourCycle_of_least3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.exists_fourCycle_of_least3

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.weighted_snc_threeFree_direct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.weighted_snc_threeFree_direct

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.snc_deletion_tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.snc_deletion_tail_bound

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.low_indegree_tail_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.low_indegree_tail_card

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.exists_inDeg_lt_r_of_least3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.exists_inDeg_lt_r_of_least3

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.universal_twoPath_ch3_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.universal_twoPath_ch3_identity

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.universal_cycle_ch3_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.universal_cycle_ch3_identity

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.exists_razborov_forbidden_of_least3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.exists_razborov_forbidden_of_least3

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.ch3_of_not_hasRazborovForbidden' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.ch3_of_not_hasRazborovForbidden

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_razborov_forbidden_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_razborov_forbidden_free

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.psi2Arc_of_automatonDual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.psi2Arc_of_automatonDual

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.psi2Arc_of_eulerian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.psi2Arc_of_eulerian

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.psi2Arc_of_sink_in_outN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.psi2Arc_of_sink_in_outN

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.psi1Arc_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.psi1Arc_unconditional

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_psi2Arc_unweighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_psi2Arc_unweighted

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_automatonDual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_automatonDual

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.not_inPendant_of_shortReturnComplete_not_tc_outPendant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.not_inPendant_of_shortReturnComplete_not_tc_outPendant

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.not_outPendant_of_shortReturnComplete_not_tc_inPendant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.not_outPendant_of_shortReturnComplete_not_tc_inPendant

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.ch3_of_shortReturnComplete_not_tc_outPendant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.ch3_of_shortReturnComplete_not_tc_outPendant

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.ch3_of_shortReturnComplete_not_tc_inPendant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.ch3_of_shortReturnComplete_not_tc_inPendant

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_shortReturnComplete_not_tc_outPendant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_shortReturnComplete_not_tc_outPendant

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_shortReturnComplete_not_tc_inPendant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_shortReturnComplete_not_tc_inPendant

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.exists_tc_or_both_pendants_of_least3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.exists_tc_or_both_pendants_of_least3

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.ch3_of_forwardSullivan_threeFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.ch3_of_forwardSullivan_threeFree

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_forwardSullivan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_forwardSullivan

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.secondOutN_eq_nonN_of_shortReturnComplete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.secondOutN_eq_nonN_of_shortReturnComplete

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.exact_razborov_twoPath_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.exact_razborov_twoPath_bound

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.outN_inter_nonN_mono_of_not_outPendant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.outN_inter_nonN_mono_of_not_outPendant

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.relay_mem_outN_of_not_tc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.relay_mem_outN_of_not_tc

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.relay_mem_inN_of_not_tc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.relay_mem_inN_of_not_tc

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.ch3_of_not_tc_sink_in_outN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.ch3_of_not_tc_sink_in_outN

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_not_tc_sink_in_outN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_not_tc_sink_in_outN

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.exists_tc_or_sinkless_outN_of_least3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.exists_tc_or_sinkless_outN_of_least3

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.sqrt_sullivan2_exact_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.sqrt_sullivan2_exact_identity

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.ch3_of_no_transitiveTriangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.ch3_of_no_transitiveTriangle

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_no_transitiveTriangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_no_transitiveTriangle

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.common_witness_in_outN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.common_witness_in_outN

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.exists_inSplit_of_outPendant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.exists_inSplit_of_outPendant

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.no_twoVertex_inSplit_of_local_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.no_twoVertex_inSplit_of_local_free

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.oneVertex_inSplit_of_hit_and_miss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.oneVertex_inSplit_of_hit_and_miss

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.oneVertex_outSplit_of_hit_and_miss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.oneVertex_outSplit_of_hit_and_miss

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.hasPiece4_of_oneVertex_inSplit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.hasPiece4_of_oneVertex_inSplit

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.piece4_spawns_two_inSplits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.piece4_spawns_two_inSplits

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.not_pendants_of_shortReturnComplete_not_tc_of_no_piece4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.not_pendants_of_shortReturnComplete_not_tc_of_no_piece4

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.ch3_of_shortReturnComplete_not_tc_of_no_piece4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.ch3_of_shortReturnComplete_not_tc_of_no_piece4

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.common_witness_in_inN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.common_witness_in_inN

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.dominates_cycle_of_two_hits_adj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.dominates_cycle_of_two_hits_adj

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.dominated_by_cycle_of_two_hits_adj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.dominated_by_cycle_of_two_hits_adj

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.exists_z_of_oneVertex_inSplit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.exists_z_of_oneVertex_inSplit

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.no_piece4_of_local_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.no_piece4_of_local_free

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.not_pendants_of_shortReturnComplete_not_tc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.not_pendants_of_shortReturnComplete_not_tc

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.ch3_of_shortReturnComplete_not_tc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.ch3_of_shortReturnComplete_not_tc

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_shortReturnComplete_not_tc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_shortReturnComplete_not_tc

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.exists_tc_of_least3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.exists_tc_of_least3

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.order_pinched_q3_of_least3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.order_pinched_q3_of_least3

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.exists_transitiveTriangle_of_least3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.exists_transitiveTriangle_of_least3

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.anatomy_q3_of_least3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.anatomy_q3_of_least3

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.sharpWeighted_ch3_of_circBlowup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.sharpWeighted_ch3_of_circBlowup

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.sharpWeighted_ch3_of_not_hasRazborovForbidden' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.sharpWeighted_ch3_of_not_hasRazborovForbidden

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.sharpWeighted_ch3_of_shortReturnComplete_not_tc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.sharpWeighted_ch3_of_shortReturnComplete_not_tc

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.sharpWeighted_ch3_of_fourFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.sharpWeighted_ch3_of_fourFree

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.weighted_sqrt_sullivan2_exact_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.weighted_sqrt_sullivan2_exact_identity

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.sharpWeighted_ch3_of_no_transitiveTriangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.sharpWeighted_ch3_of_no_transitiveTriangle

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_no_leastSharpWeighted3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_no_leastSharpWeighted3

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.LeastSharpWeightedCH3.no_nontrivial_module' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.LeastSharpWeightedCH3.no_nontrivial_module

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.LeastSharpWeightedCH3.tight_card_ge_n_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.LeastSharpWeightedCH3.tight_card_ge_n_sub_one

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.LeastSharpWeightedCH3.no_twins' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.LeastSharpWeightedCH3.no_twins

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.LeastSharpWeightedCH3.stronglyConnected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.LeastSharpWeightedCH3.stronglyConnected

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.LeastSharpWeightedCH3.exists_tc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.LeastSharpWeightedCH3.exists_tc

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.LeastSharpWeightedCH3.exists_fourCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.LeastSharpWeightedCH3.exists_fourCycle

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.LeastSharpWeightedCH3.exists_transitiveTriangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.LeastSharpWeightedCH3.exists_transitiveTriangle

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.LeastSharpWeightedCH3.exists_inLoad_lt_outLoad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.LeastSharpWeightedCH3.exists_inLoad_lt_outLoad

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.LeastSharpWeightedCH3.anatomy_summary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.LeastSharpWeightedCH3.anatomy_summary

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.exact_razborov_twoPath_bound_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.exact_razborov_twoPath_bound_weighted

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_razborov_neg_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_razborov_neg_cycle

/--
info: 'LeanCH.DirectCapstone.SquareLift.cost_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.cost_eq

/--
info: 'LeanCH.DirectCapstone.SquareLift.comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.comparison

/--
info: 'LeanCH.DirectCapstone.SquareLift.dual_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.dual_exists

/--
info: 'LeanCH.DirectCapstone.SquareLift.Dual.loss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Dual.loss

/--
info: 'LeanCH.DirectCapstone.SquareLift.Dual.low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Dual.low

/--
info: 'LeanCH.DirectCapstone.SquareLift.Dual.metzler' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Dual.metzler

/--
info: 'LeanCH.DirectCapstone.SquareLift.metzler_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.metzler_row

/--
info: 'LeanCH.DirectCapstone.SquareLift.Lower.dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Lower.dual

/--
info: 'LeanCH.DirectCapstone.SquareLift.drift_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.drift_total

/--
info: 'LeanCH.DirectCapstone.SquareLift.weighted_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.weighted_margin

/--
info: 'LeanCH.DirectCapstone.SquareLift.weighted_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.weighted_uniform

/--
info: 'LeanCH.DirectCapstone.SquareLift.excess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.excess

/--
info: 'LeanCH.DirectCapstone.SquareLift.least_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.least_loss

/--
info: 'LeanCH.DirectCapstone.SquareLift.bill_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.bill_real

/--
info: 'LeanCH.DirectCapstone.SquareLift.no_stationary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.no_stationary

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ten.eight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ten.eight

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ten.feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ten.feasible

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ten.blocked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ten.blocked

/--
info: 'LeanCH.DirectCapstone.SquareLift.separation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.separation

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_block_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_block_margin

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_block_scores' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_block_scores

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.razborov_twoPath_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.razborov_twoPath_identity

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.razborov_cycle_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.razborov_cycle_identity

/--
info: 'LeanCH.DirectCapstone.SquareLift.pair_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.pair_margin

/--
info: 'LeanCH.DirectCapstone.SquareLift.Incidence.free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Incidence.free

/--
info: 'LeanCH.DirectCapstone.SquareLift.Incidence.complete' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Incidence.complete

/--
info: 'LeanCH.DirectCapstone.SquareLift.Incidence.degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Incidence.degree

/--
info: 'LeanCH.DirectCapstone.SquareLift.Incidence.zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Incidence.zero

/--
info: 'LeanCH.DirectCapstone.SquareLift.not_universal_negative_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.not_universal_negative_cycle

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.tc_witness_back' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.tc_witness_back

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.tc_tt_modularity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.tc_tt_modularity

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.claimA1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.claimA1

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.claimA1_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.claimA1_rev

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.claimA2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.claimA2

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.claimA2_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.claimA2_rev

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.tc_tt_uniform_of_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.tc_tt_uniform_of_prime

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.tc_splitter_oneHop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.tc_splitter_oneHop

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.tc_link1_propagate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.tc_link1_propagate

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.tc_link1_propagate_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.tc_link1_propagate_rev

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.prime_dichotomy_not_pendants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.prime_dichotomy_not_pendants

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.LeastSharpWeightedCH3.exists_pendant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.LeastSharpWeightedCH3.exists_pendant

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.sharpWeighted_ch3_of_shortReturnComplete_not_pendants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.sharpWeighted_ch3_of_shortReturnComplete_not_pendants

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.ch3_of_shortReturnComplete_not_pendants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.ch3_of_shortReturnComplete_not_pendants

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_shortReturnComplete_not_pendants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.literal_CH3_of_shortReturnComplete_not_pendants

/--
info: 'LeanCH.DirectCapstone.CH3Capstone.exists_pendant_of_least3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.CH3Capstone.exists_pendant_of_least3

/--
info: 'LeanCH.DirectCapstone.SquareLift.Pays.test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Pays.test

/--
info: 'LeanCH.DirectCapstone.SquareLift.no_open_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.no_open_dual

/--
info: 'LeanCH.DirectCapstone.SquareLift.OpenDual.forget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.OpenDual.forget

/--
info: 'LeanCH.DirectCapstone.SquareLift.Fiber.left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Fiber.left

/--
info: 'LeanCH.DirectCapstone.SquareLift.Fiber.right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Fiber.right

/--
info: 'LeanCH.DirectCapstone.SquareLift.Fiber.first_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Fiber.first_test

/--
info: 'LeanCH.DirectCapstone.SquareLift.Fiber.next_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Fiber.next_test

/--
info: 'LeanCH.DirectCapstone.SquareLift.Links.realize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Links.realize

/--
info: 'LeanCH.DirectCapstone.SquareLift.Thirteen.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Thirteen.lower

/--
info: 'LeanCH.DirectCapstone.SquareLift.Thirteen.blocked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Thirteen.blocked

/--
info: 'LeanCH.DirectCapstone.SquareLift.Thirteen.feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Thirteen.feasible

/--
info: 'LeanCH.DirectCapstone.SquareLift.four_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.four_separation

/--
info: 'LeanCH.DirectCapstone.SquareLift.Table.tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Table.tangent

/--
info: 'LeanCH.DirectCapstone.SquareLift.Table.inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Table.inverse

/--
info: 'LeanCH.DirectCapstone.SquareLift.ArcCore.score' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.ArcCore.score

/--
info: 'LeanCH.DirectCapstone.SquareLift.ArcCore.restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.ArcCore.restrict

/--
info: 'LeanCH.DirectCapstone.SquareLift.ArcCore.boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.ArcCore.boundary

/--
info: 'LeanCH.DirectCapstone.SquareLift.ArcCore.Full.parents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.ArcCore.Full.parents

/--
info: 'LeanCH.DirectCapstone.SquareLift.ArcCore.thirteen_not_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.ArcCore.thirteen_not_full

/--
info: 'LeanCH.DirectCapstone.SquareLift.ArcCore.first_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.ArcCore.first_frame

/--
info: 'LeanCH.DirectCapstone.SquareLift.ArcCore.Test.no_bad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.ArcCore.Test.no_bad

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_arc_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_arc_frame

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_open_links' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_open_links

/--
info: 'LeanCH.DirectCapstone.SquareLift.Sample.edge_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Sample.edge_test

/--
info: 'LeanCH.DirectCapstone.SquareLift.pays_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.pays_iff

/--
info: 'LeanCH.DirectCapstone.SquareLift.open_iff_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.open_iff_mix

/--
info: 'LeanCH.DirectCapstone.SquareLift.TwentyEight.covered' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.TwentyEight.covered

/--
info: 'LeanCH.DirectCapstone.SquareLift.TwentyEight.blocked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.TwentyEight.blocked

/--
info: 'LeanCH.DirectCapstone.SquareLift.TwentyEight.paid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.TwentyEight.paid

/--
info: 'LeanCH.DirectCapstone.SquareLift.four_without_stationarity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.four_without_stationarity

/--
info: 'LeanCH.DirectCapstone.SquareLift.Sub.average' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Sub.average

/--
info: 'LeanCH.DirectCapstone.SquareLift.Sub.arc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Sub.arc

/--
info: 'LeanCH.DirectCapstone.SquareLift.Sub.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Sub.split

/--
info: 'LeanCH.DirectCapstone.SquareLift.Sub.lifted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Sub.lifted

/--
info: 'LeanCH.DirectCapstone.SquareLift.Reserve.pays' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Reserve.pays

/--
info: 'LeanCH.DirectCapstone.SquareLift.Reserve.subst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Reserve.subst

/--
info: 'LeanCH.DirectCapstone.SquareLift.Reserved.subst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Reserved.subst

/--
info: 'LeanCH.DirectCapstone.SquareLift.Reserved.openDual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Reserved.openDual

/--
info: 'LeanCH.DirectCapstone.SquareLift.Links.ends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Links.ends

/--
info: 'LeanCH.DirectCapstone.SquareLift.reserved_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.reserved_path

/--
info: 'LeanCH.DirectCapstone.SquareLift.Eleven.four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Eleven.four

/--
info: 'LeanCH.DirectCapstone.SquareLift.Eleven.family' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Eleven.family

/--
info: 'LeanCH.DirectCapstone.SquareLift.Table.exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Table.exchange

/--
info: 'LeanCH.DirectCapstone.SquareLift.Table.closest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Table.closest

/--
info: 'LeanCH.DirectCapstone.SquareLift.Table.Frame.strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Table.Frame.strict

/--
info: 'LeanCH.DirectCapstone.SquareLift.Table.compress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Table.compress

/--
info: 'LeanCH.DirectCapstone.SquareLift.Table.neutral_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Table.neutral_of_zero

/--
info: 'LeanCH.DirectCapstone.SquareLift.Table.basis_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Table.basis_of_pos

/--
info: 'LeanCH.DirectCapstone.SquareLift.Table.alternative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Table.alternative

/--
info: 'LeanCH.DirectCapstone.SquareLift.Table.Basis.pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Table.Basis.pair

/--
info: 'LeanCH.DirectCapstone.SquareLift.Table.Basis.energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Table.Basis.energy_eq

/--
info: 'LeanCH.DirectCapstone.SquareLift.Table.Basis.nearest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Table.Basis.nearest

/--
info: 'LeanCH.DirectCapstone.SquareLift.Table.Basis.not_neutral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Table.Basis.not_neutral

/--
info: 'LeanCH.DirectCapstone.SquareLift.Table.unit_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Table.unit_frame

/--
info: 'LeanCH.DirectCapstone.SquareLift.Table.Neutral.vector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Table.Neutral.vector

/--
info: 'LeanCH.DirectCapstone.SquareLift.Table.unpack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Table.unpack

/--
info: 'LeanCH.DirectCapstone.SquareLift.Table.forbid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Table.forbid

/--
info: 'LeanCH.DirectCapstone.SquareLift.ArcCore.neutral_pays' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.ArcCore.neutral_pays

/--
info: 'LeanCH.DirectCapstone.SquareLift.ArcCore.active_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.ArcCore.active_cover

/--
info: 'LeanCH.DirectCapstone.SquareLift.ArcCore.PivotTest.test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.ArcCore.PivotTest.test

/--
info: 'LeanCH.DirectCapstone.SquareLift.WalkTable.valid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.WalkTable.valid

/--
info: 'LeanCH.DirectCapstone.SquareLift.WalkTable.lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.WalkTable.lift

/--
info: 'LeanCH.DirectCapstone.SquareLift.WalkTable.pay_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.WalkTable.pay_open

/--
info: 'LeanCH.DirectCapstone.SquareLift.WalkTable.exclude' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.WalkTable.exclude

/--
info: 'LeanCH.DirectCapstone.SquareLift.WalkTable.alternative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.WalkTable.alternative

/--
info: 'LeanCH.DirectCapstone.SquareLift.WalkTable.sparse_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.WalkTable.sparse_iff

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_arc_pivot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_arc_pivot

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.separator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.separator

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.group' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.group

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.cross

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.internal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.internal

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.weighted

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.representative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.representative

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.cost

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.open_of_through' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.open_of_through

/--
info: 'LeanCH.DirectCapstone.SquareLift.Thirteen.detour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Thirteen.detour

/--
info: 'LeanCH.DirectCapstone.SquareLift.Thirteen.restored' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Thirteen.restored

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.discount' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.discount

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.of_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.of_perm

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.of_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.of_cycle

/--
info: 'LeanCH.DirectCapstone.SquareLift.Thirteen.restored_of_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Thirteen.restored_of_cycle

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.of_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.of_three

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.out_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.out_split

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.price_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.price_split

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.Good.subst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.Good.subst

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.Good.through' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.Good.through

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.expand

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.good_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.good_of_rows

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ten.transit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ten.transit

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ten.repair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ten.repair

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.Four.across' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.Four.across

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.Four.rotated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.Four.rotated

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.Four.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.Four.split

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.Four.off' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.Four.off

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.Four.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.Four.lower

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.Four.turn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.Four.turn

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.Four.test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.Four.test

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.Four.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.Four.sharp

/--
info: 'LeanCH.DirectCapstone.SquareLift.Transit.Four.iff_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Transit.Four.iff_sharp

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_four_transit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_four_transit

/--
info: 'LeanCH.DirectCapstone.SquareLift.Masked.strict_of_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Masked.strict_of_failure

/--
info: 'LeanCH.DirectCapstone.SquareLift.Masked.proper_of_least' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Masked.proper_of_least

/--
info: 'LeanCH.DirectCapstone.SquareLift.Masked.obtain_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Masked.obtain_seed

/--
info: 'LeanCH.DirectCapstone.SquareLift.Masked.free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Masked.free

/--
info: 'LeanCH.DirectCapstone.SquareLift.Masked.degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Masked.degree

/--
info: 'LeanCH.DirectCapstone.SquareLift.Masked.low_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Masked.low_slice

/--
info: 'LeanCH.DirectCapstone.SquareLift.Masked.local_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Masked.local_pair

/--
info: 'LeanCH.DirectCapstone.SquareLift.Masked.local_both' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Masked.local_both

/--
info: 'LeanCH.DirectCapstone.SquareLift.Masked.sum_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Masked.sum_count

/--
info: 'LeanCH.DirectCapstone.SquareLift.Masked.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Masked.crossing

/--
info: 'LeanCH.DirectCapstone.SquareLift.Masked.internal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Masked.internal

/--
info: 'LeanCH.DirectCapstone.SquareLift.Masked.Seed.near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Masked.Seed.near

/--
info: 'LeanCH.DirectCapstone.SquareLift.Masked.across_common' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Masked.across_common

/--
info: 'LeanCH.DirectCapstone.SquareLift.Masked.within_common' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Masked.within_common

/--
info: 'LeanCH.DirectCapstone.SquareLift.Masked.Seed.profile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Masked.Seed.profile

/--
info: 'LeanCH.DirectCapstone.SquareLift.Masked.Seed.expensive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Masked.Seed.expensive

/--
info: 'LeanCH.DirectCapstone.SquareLift.Masked.Seed.not_arc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Masked.Seed.not_arc

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_masked_arcs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_masked_arcs

/--
info: 'LeanCH.DirectCapstone.SquareLift.Peel.start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Peel.start

/--
info: 'LeanCH.DirectCapstone.SquareLift.Peel.reprice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Peel.reprice

/--
info: 'LeanCH.DirectCapstone.SquareLift.Peel.charge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Peel.charge_one

/--
info: 'LeanCH.DirectCapstone.SquareLift.Peel.descend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Peel.descend

/--
info: 'LeanCH.DirectCapstone.SquareLift.Peel.One.step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Peel.One.step

/--
info: 'LeanCH.DirectCapstone.SquareLift.Peel.Stuck.reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Peel.Stuck.reverse

/--
info: 'LeanCH.DirectCapstone.SquareLift.Peel.dense' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Peel.dense

/--
info: 'LeanCH.DirectCapstone.SquareLift.Peel.deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Peel.deficit

/--
info: 'LeanCH.DirectCapstone.SquareLift.Peel.spread' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Peel.spread

/--
info: 'LeanCH.DirectCapstone.SquareLift.Peel.step_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Peel.step_band

/--
info: 'LeanCH.DirectCapstone.SquareLift.Peel.step_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Peel.step_regular

/--
info: 'LeanCH.DirectCapstone.SquareLift.Peel.rule_of_ch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Peel.rule_of_ch

/--
info: 'LeanCH.DirectCapstone.literal_CH3_iff_batch_deletion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_iff_batch_deletion

/--
info: 'LeanCH.DirectCapstone.literal_CH3_iff_deletion_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_iff_deletion_rule

/--
info: 'LeanCH.DirectCapstone.SquareLift.Tail.mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Tail.mass

/--
info: 'LeanCH.DirectCapstone.SquareLift.Tail.floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Tail.floor

/--
info: 'LeanCH.DirectCapstone.SquareLift.Tail.minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Tail.minimum

/--
info: 'LeanCH.DirectCapstone.SquareLift.Tail.at_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Tail.at_minimum

/--
info: 'LeanCH.DirectCapstone.SquareLift.Tail.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Tail.transfer

/--
info: 'LeanCH.DirectCapstone.SquareLift.Tail.fraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Tail.fraction

/--
info: 'LeanCH.DirectCapstone.SquareLift.Tail.mixed_of_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Tail.mixed_of_free

/--
info: 'LeanCH.DirectCapstone.SquareLift.Tail.outgoing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Tail.outgoing

/--
info: 'LeanCH.DirectCapstone.SquareLift.Tail.counts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Tail.counts

/--
info: 'LeanCH.DirectCapstone.SquareLift.Tail.distribution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Tail.distribution

/--
info: 'LeanCH.DirectCapstone.SquareLift.Tail.many_low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Tail.many_low

/--
info: 'LeanCH.DirectCapstone.SquareLift.RowRatio.row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.RowRatio.row

/--
info: 'LeanCH.DirectCapstone.SquareLift.RowRatio.order_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.RowRatio.order_bound

/--
info: 'LeanCH.DirectCapstone.SquareLift.RowRatio.through_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.RowRatio.through_fifteen

/--
info: 'LeanCH.DirectCapstone.SquareLift.RowRatio.through_twenty_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.RowRatio.through_twenty_eight

/--
info: 'LeanCH.DirectCapstone.SquareLift.RowRatio.through_forty_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.RowRatio.through_forty_seven

/--
info: 'LeanCH.DirectCapstone.SquareLift.RowRatio.through_forty_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.RowRatio.through_forty_one

/--
info: 'LeanCH.DirectCapstone.SquareLift.RowRatio.small_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.RowRatio.small_order

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_degree_list' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_degree_list

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_many_high' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_many_high

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_mixed_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_mixed_tail

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_integer_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_integer_ratio

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_rounded_orders' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_rounded_orders

/--
info: 'LeanCH.DirectCapstone.literal_CH3_through_47' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_through_47

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.Fits.realize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.Fits.realize

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.Plan.le_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.Plan.le_price

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.Plan.realize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.Plan.realize

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.comparison

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.linear_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.linear_sum

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.bill_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.bill_bound

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.first_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.first_bound

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.same_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.same_bound

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.count

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.no_pass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.no_pass

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.Through.no_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.Through.no_shift

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.Fits.simple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.Fits.simple

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.Fits.plan_of_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.Fits.plan_of_law

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.Fits.plan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.Fits.plan

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.Plan.le_reserve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.Plan.le_reserve

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.best_credit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.best_credit

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.meets_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.meets_iff

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_discounts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_discounts

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_discount_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_discount_rule

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.keep_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.keep_le

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.keep_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.keep_bounds

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.cutback_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.cutback_fits

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.cutback_plan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.cutback_plan

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.retained_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.retained_floor

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.cutback_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.cutback_bounds

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.automatic_plan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.automatic_plan

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.regular_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.regular_law

/--
info: 'LeanCH.DirectCapstone.SquareLift.Concessions.Good.pass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Concessions.Good.pass

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_priced_subgraph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_priced_subgraph

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_automatic_discounts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_automatic_discounts

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.unique

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.reward_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.reward_max

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.column_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.column_bound

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.score_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.score_bound

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.total_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.total_bound

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.loss_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.loss_three

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.pressure

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.unit

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.first_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.first_loss

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.no_pay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.no_pay

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.Rule.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.Rule.excludes

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.pivot_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.pivot_bound

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.first_pivot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.first_pivot

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.balance_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.balance_sum

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.enough_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.enough_one

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.PivotRule.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.PivotRule.excludes

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.base_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.base_sum

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.mark_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.mark_sum

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.Certificate.test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.Certificate.test

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.robust_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.robust_iff

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.Robust.one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.Robust.one

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_ranked_corners' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_ranked_corners

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_ranked_corners' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_ranked_corners

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_ranked_pivot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_ranked_pivot

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_rank_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_rank_rule

/--
info: 'LeanCH.DirectCapstone.literal_CH_of_rank_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH_of_rank_rule

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_pivot_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_pivot_rule

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_ranked_laws' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_ranked_laws

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.both_second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.both_second

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.Robust.weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.Robust.weighted

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.Certificate.forward_sullivan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.Certificate.forward_sullivan

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.first_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.first_flat

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_prime_ranked_laws' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_prime_ranked_laws

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.Joint.test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.Joint.test

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.flexible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.flexible_iff

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.Flexible.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.Flexible.adaptive

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.Robust.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.Robust.adaptive

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.Adaptive.weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.Adaptive.weighted

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.order_to_return' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.order_to_return

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.return_to_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.return_to_order

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.adaptive_iff_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.adaptive_iff_cover

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.cover_iff_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.cover_iff_law

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.adaptive_iff_return' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.adaptive_iff_return

/--
info: 'LeanCH.DirectCapstone.SquareLift.Ranked.Joint.return_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Ranked.Joint.return_law

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_adaptive_ranked_laws' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_adaptive_ranked_laws

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_return_laws' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_return_laws

/--
info: 'LeanCH.DirectCapstone.SquareLift.Donor.move_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Donor.move_mass

/--
info: 'LeanCH.DirectCapstone.SquareLift.Donor.plan_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Donor.plan_iff

/--
info: 'LeanCH.DirectCapstone.SquareLift.Donor.Plan.certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Donor.Plan.certificate

/--
info: 'LeanCH.DirectCapstone.SquareLift.Donor.weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Donor.weighted

/--
info: 'LeanCH.DirectCapstone.SquareLift.Donor.Plan.discount' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Donor.Plan.discount

/--
info: 'LeanCH.DirectCapstone.SquareLift.Donor.Plan.all_weights' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Donor.Plan.all_weights

/--
info: 'LeanCH.DirectCapstone.SquareLift.Donor.Plan.respond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Donor.Plan.respond

/--
info: 'LeanCH.DirectCapstone.SquareLift.Donor.Respond.plan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Donor.Respond.plan

/--
info: 'LeanCH.DirectCapstone.SquareLift.Donor.respond_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Donor.respond_iff

/--
info: 'LeanCH.DirectCapstone.SquareLift.Donor.Closed.spans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Donor.Closed.spans

/--
info: 'LeanCH.DirectCapstone.SquareLift.Donor.Closed.clique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Donor.Closed.clique

/--
info: 'LeanCH.DirectCapstone.SquareLift.Donor.Closed.regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Donor.Closed.regular

/--
info: 'LeanCH.DirectCapstone.SquareLift.Donor.no_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Donor.no_closed

/--
info: 'LeanCH.DirectCapstone.SquareLift.Donor.sole_min' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Donor.sole_min

/--
info: 'LeanCH.DirectCapstone.SquareLift.Donor.minimum_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Donor.minimum_safe

/--
info: 'LeanCH.DirectCapstone.SquareLift.Donor.aggregate_iff_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Donor.aggregate_iff_degree

/--
info: 'LeanCH.DirectCapstone.SquareLift.Donor.aggregate_iff_away' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Donor.aggregate_iff_away

/--
info: 'LeanCH.DirectCapstone.SquareLift.Donor.first_children' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Donor.first_children

/--
info: 'LeanCH.DirectCapstone.SquareLift.Donor.ready' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Donor.ready

/--
info: 'LeanCH.DirectCapstone.SquareLift.Donor.Lift.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Donor.Lift.excludes

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_deletion_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_deletion_lift

/--
info: 'LeanCH.DirectCapstone.SquareLift.Window.table' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Window.table

/--
info: 'LeanCH.DirectCapstone.SquareLift.Window.rates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Window.rates

/--
info: 'LeanCH.DirectCapstone.SquareLift.Window.sum_price_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Window.sum_price_mul

/--
info: 'LeanCH.DirectCapstone.SquareLift.Window.Frame.base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Window.Frame.base

/--
info: 'LeanCH.DirectCapstone.SquareLift.Window.Frame.bill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Window.Frame.bill

/--
info: 'LeanCH.DirectCapstone.SquareLift.Window.Frame.column' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Window.Frame.column

/--
info: 'LeanCH.DirectCapstone.SquareLift.Window.Frame.law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Window.Frame.law

/--
info: 'LeanCH.DirectCapstone.SquareLift.Window.Law.weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Window.Law.weighted

/--
info: 'LeanCH.DirectCapstone.SquareLift.Window.frame_of_narrow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Window.frame_of_narrow

/--
info: 'LeanCH.DirectCapstone.SquareLift.Window.narrow_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Window.narrow_law

/--
info: 'LeanCH.DirectCapstone.SquareLift.Window.law_of_third' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Window.law_of_third

/--
info: 'LeanCH.DirectCapstone.SquareLift.Window.law_of_narrow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Window.law_of_narrow

/--
info: 'LeanCH.DirectCapstone.SquareLift.Window.weighted_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Window.weighted_iff

/--
info: 'LeanCH.DirectCapstone.SquareLift.Window.Picks.compare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Window.Picks.compare

/--
info: 'LeanCH.DirectCapstone.SquareLift.Window.Picks.row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Window.Picks.row

/--
info: 'LeanCH.DirectCapstone.SquareLift.Window.Law.blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Window.Law.blocks

/--
info: 'LeanCH.DirectCapstone.SquareLift.Window.Picks.narrow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Window.Picks.narrow

/--
info: 'LeanCH.DirectCapstone.SquareLift.Window.Picks.descend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Window.Picks.descend

/--
info: 'LeanCH.DirectCapstone.SquareLift.Window.Reduction.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Window.Reduction.excludes

/--
info: 'LeanCH.DirectCapstone.SquareLift.Turns.subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Turns.subset

/--
info: 'LeanCH.DirectCapstone.SquareLift.Turns.law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Turns.law

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_circular_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_circular_blocks

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_window_or_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_window_or_lift

/--
info: 'LeanCH.DirectCapstone.SquareLift.TurnPairs.Chart.integer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.TurnPairs.Chart.integer

/--
info: 'LeanCH.DirectCapstone.SquareLift.TurnPairs.Chart.law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.TurnPairs.Chart.law

/--
info: 'LeanCH.DirectCapstone.SquareLift.TurnPairs.Chart.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.TurnPairs.Chart.excludes

/--
info: 'LeanCH.DirectCapstone.SelectorFiber.light' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SelectorFiber.light

/--
info: 'LeanCH.DirectCapstone.SquareLift.GroupExits.Plan.sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.GroupExits.Plan.sum_bound

/--
info: 'LeanCH.DirectCapstone.SquareLift.GroupExits.Plan.discount' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.GroupExits.Plan.discount

/--
info: 'LeanCH.DirectCapstone.SquareLift.GroupExits.Plan.half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.GroupExits.Plan.half

/--
info: 'LeanCH.DirectCapstone.SquareLift.GroupExits.Plan.weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.GroupExits.Plan.weighted

/--
info: 'LeanCH.DirectCapstone.SquareLift.GroupExits.Plan.of_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.GroupExits.Plan.of_small

/--
info: 'LeanCH.DirectCapstone.SquareLift.GroupExits.Plan.threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.GroupExits.Plan.threshold

/--
info: 'LeanCH.DirectCapstone.SquareLift.GroupExits.Layout.plan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.GroupExits.Layout.plan

/--
info: 'LeanCH.DirectCapstone.SquareLift.GroupExits.Layout.weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.GroupExits.Layout.weighted

/--
info: 'LeanCH.DirectCapstone.SquareLift.GroupExits.Layout.count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.GroupExits.Layout.count

/--
info: 'LeanCH.DirectCapstone.SquareLift.GroupExits.three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.GroupExits.three

/--
info: 'LeanCH.DirectCapstone.SquareLift.GroupExits.GroupPaid.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.GroupExits.GroupPaid.excludes

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_group_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_group_charge

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_terminal_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_terminal_classes

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_group_or_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_group_or_lift

/--
info: 'LeanCH.DirectCapstone.SquareLift.GroupExits.Layout.at_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.GroupExits.Layout.at_rows

/--
info: 'LeanCH.DirectCapstone.SquareLift.GroupExits.Plan.release' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.GroupExits.Plan.release

/--
info: 'LeanCH.DirectCapstone.SquareLift.GroupExits.release_bill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.GroupExits.release_bill

/--
info: 'LeanCH.DirectCapstone.SquareLift.GroupExits.optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.GroupExits.optimal

/--
info: 'LeanCH.DirectCapstone.SquareLift.GroupExits.Plan.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.GroupExits.Plan.adaptive

/--
info: 'LeanCH.DirectCapstone.SquareLift.GroupExits.Layout.ranked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.GroupExits.Layout.ranked

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_ranked_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_ranked_classes

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_adjusted_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_adjusted_charge

/--
info: 'LeanCH.DirectCapstone.PathPrune.ArcLayer.scale_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.ArcLayer.scale_of

/--
info: 'LeanCH.DirectCapstone.PathPrune.ArcLayer.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.ArcLayer.bound

/--
info: 'LeanCH.DirectCapstone.PathPrune.Focus.single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Focus.single

/--
info: 'LeanCH.DirectCapstone.PathPrune.Focus.Zone.grow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Focus.Zone.grow

/--
info: 'LeanCH.DirectCapstone.PathPrune.Focus.Zone.cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Focus.Zone.cuts

/--
info: 'LeanCH.DirectCapstone.PathPrune.Focus.Zone.point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Focus.Zone.point

/--
info: 'LeanCH.DirectCapstone.PathPrune.Focus.Zone.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Focus.Zone.total

/--
info: 'LeanCH.DirectCapstone.PathPrune.Focus.constants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Focus.constants

/--
info: 'LeanCH.DirectCapstone.PathPrune.Focus.diff_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Focus.diff_pos

/--
info: 'LeanCH.DirectCapstone.PathPrune.Focus.pool_zone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Focus.pool_zone

/--
info: 'LeanCH.DirectCapstone.PathPrune.Focus.Pool.expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Focus.Pool.expansion

/--
info: 'LeanCH.DirectCapstone.PathPrune.Focus.rectangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Focus.rectangle

/--
info: 'LeanCH.DirectCapstone.PathPrune.Focus.indegree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PathPrune.Focus.indegree

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_missed_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_missed_rectangle

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_one_indegree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_one_indegree

/--
info: 'LeanCH.DirectCapstone.SquareLift.CycleDiscount.Fits.weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.CycleDiscount.Fits.weighted

/--
info: 'LeanCH.DirectCapstone.Wheel.Graded.threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Graded.threshold

/--
info: 'LeanCH.DirectCapstone.Wheel.Graded.convert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Graded.convert

/--
info: 'LeanCH.DirectCapstone.Wheel.Graded.dense_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Graded.dense_cover

/--
info: 'LeanCH.DirectCapstone.Wheel.Graded.tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Graded.tail

/--
info: 'LeanCH.DirectCapstone.Wheel.Graded.many' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Graded.many

/--
info: 'LeanCH.DirectCapstone.Wheel.Graded.fractional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Graded.fractional

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_fractional_shortfalls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_fractional_shortfalls

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_fractional_rim_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_fractional_rim_hits

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_rim_packing_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_rim_packing_bound

/--
info: 'LeanCH.DirectCapstone.Wheel.Graded.Context.disjoint_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Graded.Context.disjoint_cost

/--
info: 'LeanCH.DirectCapstone.Wheel.Graded.Context.parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Graded.Context.parent

/--
info: 'LeanCH.DirectCapstone.Wheel.Graded.Context.diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Graded.Context.diff

/--
info: 'LeanCH.DirectCapstone.Wheel.Graded.Context.average' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Graded.Context.average

/--
info: 'LeanCH.DirectCapstone.Wheel.Graded.Context.band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Graded.Context.band

/--
info: 'LeanCH.DirectCapstone.Wheel.Graded.Context.schedule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Graded.Context.schedule

/--
info: 'LeanCH.DirectCapstone.Wheel.Graded.square_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Wheel.Graded.square_root

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_square_root_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_square_root_packing

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.Limit.law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.Limit.law

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.Limit.retained' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.Limit.retained

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.Limit.unused' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.Limit.unused

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.mixed

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.linear

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.total

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.mean

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.common' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.common

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.capped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.capped

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.Local.trim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.Local.trim

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.RowCaps.exclude' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.RowCaps.exclude

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.three

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.Transfer.small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.Transfer.small

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.first_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.first_cost

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.no_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.no_transfer

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_gap_caps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_gap_caps

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_local_degree_list' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_local_degree_list

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_local_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_local_three

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_shortfall_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_shortfall_transfer

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.first_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.first_limit

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.extra' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.extra

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.first_extra' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.first_extra

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.adjusted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.adjusted

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.almost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.almost

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.near

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_adjusted_shortfalls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_adjusted_shortfalls

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_one_unmatched' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_one_unmatched

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.canonical

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.Route.test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.Route.test

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.Route.pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.Route.pair

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.Route.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.Route.bound

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.Repairs.small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.Repairs.small

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.no_repair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.no_repair

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_gap_repair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_gap_repair

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_mass_routing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_mass_routing

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.Tariff.dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.Tariff.dual

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.Tariff.row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.Tariff.row

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.priced_iff_route' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.priced_iff_route

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.tilt_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.tilt_mass

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.tilt_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.tilt_gain

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.TiltCuts.repairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.TiltCuts.repairs

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.scale_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.scale_cap

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.scale_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.scale_first

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.first_tilt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.first_tilt

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_tilt_cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_tilt_cuts

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_degree_tilt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_degree_tilt

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.mix_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.mix_interval

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.charge_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.charge_bound

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.repair_of_responses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.repair_of_responses

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.Route.value_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.Route.value_le

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.responds_of_route' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.responds_of_route

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.responds_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.responds_iff

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.repairs_iff_responds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.repairs_iff_responds

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.head_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.head_iff

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_head_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_head_test

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.deficit_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.deficit_degree

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.hinge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.hinge

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.overlap

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.row_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.row_max

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.attains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.attains

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.reverse_min' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.reverse_min

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.parent_share' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.parent_share

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.forward_fraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.forward_fraction

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.square_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.square_budget

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.share_column' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.share_column

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.per_arc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.per_arc

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.priced_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.priced_row

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.priced_meet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.priced_meet

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.boundary

/--
info: 'LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SquareLift.Shortfall.MatchCost.moment

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_unmatched_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_unmatched_moments

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_one_unmatched_per_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_one_unmatched_per_row

/--
info: 'LeanCH.DirectCapstone.HingePair.difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.difference

/--
info: 'LeanCH.DirectCapstone.HingePair.Obstruction.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.Obstruction.recover

/--
info: 'LeanCH.DirectCapstone.HingePair.conserve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.conserve

/--
info: 'LeanCH.DirectCapstone.HingePair.Obstruction.negative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.Obstruction.negative

/--
info: 'LeanCH.DirectCapstone.HingePair.Obstruction.reject' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.Obstruction.reject

/--
info: 'LeanCH.DirectCapstone.HingePair.at_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.at_minimum

/--
info: 'LeanCH.DirectCapstone.HingePair.exists_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.exists_obstruction

/--
info: 'LeanCH.DirectCapstone.HingePair.iff_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.iff_obstruction

/--
info: 'LeanCH.DirectCapstone.HingePair.symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.symmetric

/--
info: 'LeanCH.DirectCapstone.HingePair.Obstruction.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.Obstruction.conflict

/--
info: 'LeanCH.DirectCapstone.HingePair.SignedCover.exclude' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.SignedCover.exclude

/--
info: 'LeanCH.DirectCapstone.HingePair.signedCover_of_pivot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.signedCover_of_pivot

/--
info: 'LeanCH.DirectCapstone.HingePair.Obstruction.live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.Obstruction.live

/--
info: 'LeanCH.DirectCapstone.HingePair.of_deletions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.of_deletions

/--
info: 'LeanCH.DirectCapstone.HingePair.of_strong_covers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.of_strong_covers

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_no_hinge_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_no_hinge_pair

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_signed_hinge_covers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_signed_hinge_covers

/--
info: 'LeanCH.DirectCapstone.HingePair.Obstruction.cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.Obstruction.cost

/--
info: 'LeanCH.DirectCapstone.HingePair.Children.deletions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.Children.deletions

/--
info: 'LeanCH.DirectCapstone.HingePair.of_strong_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.of_strong_steps

/--
info: 'LeanCH.DirectCapstone.HingePair.split_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.split_value

/--
info: 'LeanCH.DirectCapstone.HingePair.exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.exchange

/--
info: 'LeanCH.DirectCapstone.HingePair.Obstruction.reverse_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.Obstruction.reverse_cut

/--
info: 'LeanCH.DirectCapstone.HingePair.Obstruction.reverse_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.Obstruction.reverse_value

/--
info: 'LeanCH.DirectCapstone.HingePair.Obstruction.reverse_reject' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.Obstruction.reverse_reject

/--
info: 'LeanCH.DirectCapstone.HingePair.reversal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.reversal

/--
info: 'LeanCH.DirectCapstone.HingePair.Floor.homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.Floor.homogeneous

/--
info: 'LeanCH.DirectCapstone.HingePair.Obstruction.mass_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.Obstruction.mass_gap

/--
info: 'LeanCH.DirectCapstone.HingePair.heavy_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.heavy_iff

/--
info: 'LeanCH.DirectCapstone.HingePair.Children.prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.Children.prime

/--
info: 'LeanCH.DirectCapstone.HingePair.SignedCover.tilt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.SignedCover.tilt

/--
info: 'LeanCH.DirectCapstone.HingePair.Tilt.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.Tilt.conflict

/--
info: 'LeanCH.DirectCapstone.HingePair.TiltCover.exclude' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.TiltCover.exclude

/--
info: 'LeanCH.DirectCapstone.HingePair.Children.reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.Children.reverse

/--
info: 'LeanCH.DirectCapstone.HingePair.Strategy.close' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.HingePair.Strategy.close

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_prime_hinge_strategy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_prime_hinge_strategy

/--
info: 'LeanCH.DirectCapstone.Q3ArcHeadClosure.pure_arc_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Q3ArcHeadClosure.pure_arc_bound

/--
info: 'LeanCH.DirectCapstone.ArcSavings.regroup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcSavings.regroup

/--
info: 'LeanCH.DirectCapstone.ArcSavings.core_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcSavings.core_bound

/--
info: 'LeanCH.DirectCapstone.ArcSavings.core_best' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcSavings.core_best

/--
info: 'LeanCH.DirectCapstone.ArcSavings.cheapest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcSavings.cheapest

/--
info: 'LeanCH.DirectCapstone.ArcSavings.core_shortfall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcSavings.core_shortfall

/--
info: 'LeanCH.DirectCapstone.ArcSavings.of_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcSavings.of_first

/--
info: 'LeanCH.DirectCapstone.ArcSavings.rates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcSavings.rates

/--
info: 'LeanCH.DirectCapstone.ArcSavings.win_of_saving' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcSavings.win_of_saving

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_arc_choices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_arc_choices

/--
info: 'LeanCH.DirectCapstone.Q3ArcHeadClosure.peak_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Q3ArcHeadClosure.peak_cap

/--
info: 'LeanCH.DirectCapstone.Q3ArcHeadClosure.peak_compare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Q3ArcHeadClosure.peak_compare

/--
info: 'LeanCH.DirectCapstone.Q3ArcHeadClosure.peak_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Q3ArcHeadClosure.peak_floor

/--
info: 'LeanCH.DirectCapstone.Q3ArcHeadClosure.shift_peak' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.Q3ArcHeadClosure.shift_peak

/--
info: 'LeanCH.DirectCapstone.ArcSavings.no_payment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcSavings.no_payment

/--
info: 'LeanCH.DirectCapstone.ArcSavings.pays_of_win' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.ArcSavings.pays_of_win

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_signed_peaks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_signed_peaks

/--
info: 'LeanCH.DirectCapstone.PeriodFour.free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PeriodFour.free

/--
info: 'LeanCH.DirectCapstone.PeriodFour.second_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PeriodFour.second_bound

/--
info: 'LeanCH.DirectCapstone.PeriodFour.order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PeriodFour.order

/--
info: 'LeanCH.DirectCapstone.PeriodFour.regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PeriodFour.regular

/--
info: 'LeanCH.DirectCapstone.PeriodFour.weight_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PeriodFour.weight_in

/--
info: 'LeanCH.DirectCapstone.PeriodFour.local_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PeriodFour.local_upper

/--
info: 'LeanCH.DirectCapstone.PeriodFour.stationary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PeriodFour.stationary

/--
info: 'LeanCH.DirectCapstone.PeriodFour.shortfall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PeriodFour.shortfall

/--
info: 'LeanCH.DirectCapstone.PeriodFour.not_target' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PeriodFour.not_target

/--
info: 'LeanCH.DirectCapstone.PeriodFour.no_flows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PeriodFour.no_flows

/--
info: 'LeanCH.DirectCapstone.PeriodFour.strong' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PeriodFour.strong

/--
info: 'LeanCH.DirectCapstone.PeriodFour.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PeriodFour.unique

/--
info: 'LeanCH.DirectCapstone.PeriodFour.stationary_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PeriodFour.stationary_fails

/--
info: 'LeanCH.DirectCapstone.PeriodFour.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PeriodFour.counterexample

/--
info: 'LeanCH.DirectCapstone.PeriodFour.not_universal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PeriodFour.not_universal

/--
info: 'LeanCH.DirectCapstone.PeriodFour.second_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PeriodFour.second_exact

/--
info: 'LeanCH.DirectCapstone.PeriodFour.local_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.PeriodFour.local_exact

/--
info: 'LeanCH.DirectCapstone.StationaryLevel.of_transform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StationaryLevel.of_transform

/--
info: 'LeanCH.DirectCapstone.StationaryLevel.iff_transform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StationaryLevel.iff_transform

/--
info: 'LeanCH.DirectCapstone.StationaryLevel.of_target' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StationaryLevel.of_target

/--
info: 'LeanCH.DirectCapstone.StationaryLevel.order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StationaryLevel.order

/--
info: 'LeanCH.DirectCapstone.StationaryLevel.four_types' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StationaryLevel.four_types

/--
info: 'LeanCH.DirectCapstone.StationaryLevel.pays_period' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StationaryLevel.pays_period

/--
info: 'LeanCH.DirectCapstone.StationaryLevel.strict_repair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StationaryLevel.strict_repair

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_stationary_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_stationary_level

/--
info: 'LeanCH.DirectCapstone.StationaryFlux.internal_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StationaryFlux.internal_energy

/--
info: 'LeanCH.DirectCapstone.StationaryFlux.reserve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StationaryFlux.reserve

/--
info: 'LeanCH.DirectCapstone.StationaryFlux.fifth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StationaryFlux.fifth

/--
info: 'LeanCH.DirectCapstone.StationaryFlux.local_of_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StationaryFlux.local_of_price

/--
info: 'LeanCH.DirectCapstone.StationaryFlux.local_of_internal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StationaryFlux.local_of_internal

/--
info: 'LeanCH.DirectCapstone.StationaryFlux.local_of_global' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StationaryFlux.local_of_global

/--
info: 'LeanCH.DirectCapstone.StationaryFlux.order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StationaryFlux.order

/--
info: 'LeanCH.DirectCapstone.StationaryFlux.local_of_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StationaryFlux.local_of_charge

/--
info: 'LeanCH.DirectCapstone.StationaryFlux.order_of_peeling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StationaryFlux.order_of_peeling

/--
info: 'LeanCH.DirectCapstone.StationaryFlux.order_of_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.StationaryFlux.order_of_small

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_stationary_head' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_stationary_head

/--
info: 'LeanCH.DirectCapstone.SharedPayment.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.lower

/--
info: 'LeanCH.DirectCapstone.SharedPayment.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.sharp

/--
info: 'LeanCH.DirectCapstone.SharedPayment.iff_prices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.iff_prices

/--
info: 'LeanCH.DirectCapstone.SharedPayment.weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.weighted

/--
info: 'LeanCH.DirectCapstone.SharedPayment.order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.order

/--
info: 'LeanCH.DirectCapstone.SharedPayment.Blocks.product_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.Blocks.product_law

/--
info: 'LeanCH.DirectCapstone.SharedPayment.Blocks.margin_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.Blocks.margin_ge

/--
info: 'LeanCH.DirectCapstone.SharedPayment.Blocks.order_of_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.Blocks.order_of_total

/--
info: 'LeanCH.DirectCapstone.SharedPayment.slot_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.slot_columns

/--
info: 'LeanCH.DirectCapstone.SharedPayment.slot_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.slot_margin

/--
info: 'LeanCH.DirectCapstone.SharedPayment.slot_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.slot_exact

/--
info: 'LeanCH.DirectCapstone.SharedPayment.slot_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.slot_separation

/--
info: 'LeanCH.DirectCapstone.SharedPayment.slot_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.slot_order

/--
info: 'LeanCH.DirectCapstone.SharedPayment.Failure.relabel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.Failure.relabel

/--
info: 'LeanCH.DirectCapstone.SharedPayment.Blocks.split_load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.Blocks.split_load

/--
info: 'LeanCH.DirectCapstone.SharedPayment.Blocks.descend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.Blocks.descend

/--
info: 'LeanCH.DirectCapstone.SharedPayment.Failure.smaller' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.Failure.smaller

/--
info: 'LeanCH.DirectCapstone.SharedPayment.Failure.closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.Failure.closed

/--
info: 'LeanCH.DirectCapstone.SharedPayment.Failure.strong' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.Failure.strong

/--
info: 'LeanCH.DirectCapstone.SharedPayment.prime_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.prime_obstruction

/--
info: 'LeanCH.DirectCapstone.SharedPayment.start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.start

/--
info: 'LeanCH.DirectCapstone.SharedPayment.of_not_CH3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.of_not_CH3

/--
info: 'LeanCH.DirectCapstone.SharedPayment.drift_column' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.drift_column

/--
info: 'LeanCH.DirectCapstone.SharedPayment.diff_vanishes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.diff_vanishes

/--
info: 'LeanCH.DirectCapstone.SharedPayment.of_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.of_base

/--
info: 'LeanCH.DirectCapstone.SharedPayment.all_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.all_signed

/--
info: 'LeanCH.DirectCapstone.SharedPayment.Failure.no_positive_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.Failure.no_positive_base

/--
info: 'LeanCH.DirectCapstone.SharedPayment.no_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.no_weak

/--
info: 'LeanCH.DirectCapstone.SharedPayment.no_tied_regime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.no_tied_regime

/--
info: 'LeanCH.DirectCapstone.SharedPayment.deficit_gt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.deficit_gt_one

/--
info: 'LeanCH.DirectCapstone.SharedPayment.strict_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.strict_row

/--
info: 'LeanCH.DirectCapstone.SharedPayment.strict_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.SharedPayment.strict_columns

/--
info: 'LeanCH.DirectCapstone.VertexExchange.realize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.realize

/--
info: 'LeanCH.DirectCapstone.VertexExchange.cheaper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.cheaper

/--
info: 'LeanCH.DirectCapstone.VertexExchange.of_edit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.of_edit

/--
info: 'LeanCH.DirectCapstone.VertexExchange.flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.flat

/--
info: 'LeanCH.DirectCapstone.VertexExchange.saves_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.saves_iff

/--
info: 'LeanCH.DirectCapstone.VertexExchange.unique_response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.unique_response

/--
info: 'LeanCH.DirectCapstone.VertexExchange.Response.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.Response.total

/--
info: 'LeanCH.DirectCapstone.VertexExchange.first_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.first_zero

/--
info: 'LeanCH.DirectCapstone.VertexExchange.Pivot.saves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.Pivot.saves

/--
info: 'LeanCH.DirectCapstone.VertexExchange.minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.minimum

/--
info: 'LeanCH.DirectCapstone.VertexExchange.asymmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.asymmetric

/--
info: 'LeanCH.DirectCapstone.VertexExchange.no_pass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.no_pass

/--
info: 'LeanCH.DirectCapstone.VertexExchange.no_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.no_pair

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_vertex_pivot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_vertex_pivot

/--
info: 'LeanCH.DirectCapstone.VertexExchange.Local.pivot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.Local.pivot

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_nonedge_pivot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_nonedge_pivot

/--
info: 'LeanCH.DirectCapstone.VertexExchange.Levels.extension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.Levels.extension

/--
info: 'LeanCH.DirectCapstone.VertexExchange.Sharp.twoLevels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.Sharp.twoLevels

/--
info: 'LeanCH.DirectCapstone.VertexExchange.delete_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.delete_one

/--
info: 'LeanCH.DirectCapstone.VertexExchange.sharp_succ_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.sharp_succ_iff

/--
info: 'LeanCH.DirectCapstone.VertexExchange.sharp_succ_iff_third' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.sharp_succ_iff_third

/--
info: 'LeanCH.DirectCapstone.VertexExchange.two_deletions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.two_deletions

/--
info: 'LeanCH.DirectCapstone.VertexExchange.sharp_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.sharp_of_fixed

/--
info: 'LeanCH.DirectCapstone.VertexExchange.literal_third' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.literal_third

/--
info: 'LeanCH.DirectCapstone.VertexExchange.global_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.global_floor

/--
info: 'LeanCH.DirectCapstone.VertexExchange.TwoLevels.reserve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.TwoLevels.reserve

/--
info: 'LeanCH.DirectCapstone.VertexExchange.all_smaller' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.all_smaller

/--
info: 'LeanCH.DirectCapstone.VertexExchange.clipped_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.clipped_floor

/--
info: 'LeanCH.DirectCapstone.VertexExchange.no_sweep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.no_sweep

/--
info: 'LeanCH.DirectCapstone.VertexExchange.of_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.of_failure

/--
info: 'LeanCH.DirectCapstone.literal_CH3_iff_third' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_iff_third

/--
info: 'LeanCH.DirectCapstone.literal_CH3_iff_two_levels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_iff_two_levels

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_sweep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_sweep

/--
info: 'LeanCH.DirectCapstone.VertexExchange.swap_load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.swap_load

/--
info: 'LeanCH.DirectCapstone.VertexExchange.Center.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.Center.lower

/--
info: 'LeanCH.DirectCapstone.VertexExchange.Caps.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.Caps.upper

/--
info: 'LeanCH.DirectCapstone.VertexExchange.Center.gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.Center.gap

/--
info: 'LeanCH.DirectCapstone.VertexExchange.Center.clash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.Center.clash

/--
info: 'LeanCH.DirectCapstone.VertexExchange.Center.attains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.Center.attains

/--
info: 'LeanCH.DirectCapstone.VertexExchange.deletion_center' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.deletion_center

/--
info: 'LeanCH.DirectCapstone.VertexExchange.deletedMass_reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.deletedMass_reverse

/--
info: 'LeanCH.DirectCapstone.VertexExchange.cap_optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.cap_optimum

/--
info: 'LeanCH.DirectCapstone.VertexExchange.Center.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.Center.pressure

/--
info: 'LeanCH.DirectCapstone.VertexExchange.Price.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.Price.cover

/--
info: 'LeanCH.DirectCapstone.VertexExchange.Center.cover_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.Center.cover_floor

/--
info: 'LeanCH.DirectCapstone.VertexExchange.deletion_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.deletion_price

/--
info: 'LeanCH.DirectCapstone.VertexExchange.cover_clash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.cover_clash

/--
info: 'LeanCH.DirectCapstone.VertexExchange.Center.strict_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.Center.strict_floor

/--
info: 'LeanCH.DirectCapstone.VertexExchange.fractional_target' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.fractional_target

/--
info: 'LeanCH.DirectCapstone.VertexExchange.sink_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.sink_floor

/--
info: 'LeanCH.DirectCapstone.VertexExchange.two_targets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.two_targets

/--
info: 'LeanCH.DirectCapstone.VertexExchange.Upper.eliminate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.VertexExchange.Upper.eliminate

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_third_clash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_third_clash

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Accounts.average' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Accounts.average

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Accounts.square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Accounts.square

/--
info: 'LeanCH.DirectCapstone.LoadCollision.energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.energy

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Safe.accounts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Safe.accounts

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Average.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Average.bound

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Q_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Q_mono

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Layout.combine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Layout.combine

/--
info: 'LeanCH.DirectCapstone.LoadCollision.sink_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.sink_step

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Built.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Built.bounds

/--
info: 'LeanCH.DirectCapstone.LoadCollision.OutAcyclic.built' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.OutAcyclic.built

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Built.density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Built.density

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Built.count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Built.count

/--
info: 'LeanCH.DirectCapstone.LoadCollision.average_join' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.average_join

/--
info: 'LeanCH.DirectCapstone.LoadCollision.average_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.average_cut

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Paid.average' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Paid.average

/--
info: 'LeanCH.DirectCapstone.LoadCollision.average_of_prices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.average_of_prices

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_load_groups' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_load_groups

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_load_prices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_load_prices

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Safe.compare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Safe.compare

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.Test.form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.Test.form

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.sources' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.sources

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.targets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.targets

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.combine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.combine

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.uncovered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.uncovered

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.test_of_repairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.test_of_repairs

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.test_of_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.test_of_acyclic

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.Test.shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.Test.shift

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.Test.slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.Test.slice

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.Kernel.test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.Kernel.test

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.Test.kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.Test.kernel

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.test_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.test_iff

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.Kernel.quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.Kernel.quadratic

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.Quadratic.kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.Quadratic.kernel

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.quadratic_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.quadratic_iff

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.Kernel.scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.Kernel.scaled

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.Scaled.slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.Scaled.slice

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.Scaled.phi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.Scaled.phi

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.Scaled.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.Scaled.pressure

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.Scaled.flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.Scaled.flat

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.Scaled.stationary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.Scaled.stationary

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.Scaled.eulerian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.Scaled.eulerian

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.Scaled.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.Scaled.excludes

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.FlatLaw.escape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.FlatLaw.escape

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.flat_of_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.flat_of_first

/--
info: 'LeanCH.DirectCapstone.LoadCollision.Transport.Scaled.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.LoadCollision.Transport.Scaled.diagonal

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_transport

/--
info: 'LeanCH.DirectCapstone.GapPotential.drift_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.GapPotential.drift_eq

/--
info: 'LeanCH.DirectCapstone.GapPotential.drift_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.GapPotential.drift_floor

/--
info: 'LeanCH.DirectCapstone.GapPotential.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.GapPotential.solution

/--
info: 'LeanCH.DirectCapstone.GapPotential.no_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.GapPotential.no_base

/--
info: 'LeanCH.DirectCapstone.GapPotential.Equation.balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.GapPotential.Equation.balance

/--
info: 'LeanCH.DirectCapstone.GapPotential.Equation.close' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.GapPotential.Equation.close

/--
info: 'LeanCH.DirectCapstone.GapPotential.Equation.clipped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.GapPotential.Equation.clipped

/--
info: 'LeanCH.DirectCapstone.GapPotential.response_iff_mixture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.GapPotential.response_iff_mixture

/--
info: 'LeanCH.DirectCapstone.GapPotential.response_iff_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.GapPotential.response_iff_base

/--
info: 'LeanCH.DirectCapstone.GapPotential.strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.GapPotential.strict

/--
info: 'LeanCH.DirectCapstone.GapPotential.exists_violation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.GapPotential.exists_violation

/--
info: 'LeanCH.DirectCapstone.GapPotential.mixture_below' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.GapPotential.mixture_below

/--
info: 'LeanCH.DirectCapstone.GapPotential.SmallOmissions.below' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.GapPotential.SmallOmissions.below

/--
info: 'LeanCH.DirectCapstone.GapPotential.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.GapPotential.adaptive

/--
info: 'LeanCH.DirectCapstone.GapPotential.masks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.GapPotential.masks

/--
info: 'LeanCH.DirectCapstone.GapPotential.Plan.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.GapPotential.Plan.sound

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_gap_column' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_gap_column

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_gap_discounts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_gap_discounts

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_adaptive_omissions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_adaptive_omissions

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_gap_plan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_gap_plan

/--
info: 'LeanCH.DirectCapstone.GapPotential.round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.GapPotential.round

/--
info: 'LeanCH.DirectCapstone.GapPotential.Fractional.row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.GapPotential.Fractional.row

/--
info: 'LeanCH.DirectCapstone.literal_CH3_of_fractional_omissions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.DirectCapstone.literal_CH3_of_fractional_omissions
