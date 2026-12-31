module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_partition_zero_section_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_partition_zero_section_class

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K]

variable {F : LocallyDiscrete (Over (Spec (CommRingCat.of K)))ᵒᵖ ⥤ᵖ Cat.{0, 1}}
  {hF : ∀ U : (Over (Spec (CommRingCat.of K)))ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
  {hStk : F.IsStack (Scheme.fppfTopology.over (Spec (CommRingCat.of K)))}
  (site : @StackBigFlatSite (Spec (CommRingCat.of K)) F (fun T => hF (op T)))

local notation "Xₛ" => StackOver.ofSlice F hF hStk
set_option quotPrecheck false in
local notation "Rₑ" => structureSheafCommRing (Xₛ).X.toSchPseudofunctor
set_option quotPrecheck false in
local notation "R𝒻" => site.structureSheafAsSmall.{0, 1, 1}
set_option quotPrecheck false in
local notation "J𝒻" => (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology

set_option quotPrecheck false in
local notation "dualPicard(" h ", " v ", " E ")" =>
  dmStackDualPicard F hF hStk site h v E

/-- The partition zero-section class is the sum of the pushforwards of the chart classes. -/
theorem conePartitionZeroSectionClass_eq
    [GrothendieckTopology.HasSheafCompose J𝒻 (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify J𝒻 AddCommGrpCat.{1}] [GrothendieckTopology.WEqualsLocallyBijective J𝒻 AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R𝒻))]
    [HasDerivedCategory.{1} (Sheaf J𝒻 AddCommGrpCat.{1})]
    (hX : IsSeparatedDMFiniteType Xₛ)
    [HasDerivedCategory.{1}
      (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (Xₛ).X.toSchPseudofunctor)))]
    (v : Sheaf.RingedToposMorphism Rₑ R𝒻)
    (E : DerivedCategory
      (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (Xₛ).X.toSchPseudofunctor))))
    {Ecal : StackInGroupoids.{0}}
    {cone : PresentationCompatibleClosedSubconeStack Xₛ Ecal}
    {model : Ecal.toSchPseudofunctor.CoGrothendieck ≌ (dualPicard(hX.1, v, E)).CoGrothendieck}
    {ι : Type} [Fintype ι]
    (partition : ConePresentationPartition Xₛ ι)
    (hPiece : ∀ i : ι, IsSeparatedDMFiniteType ((partition.piece i).toStackOver Xₛ))
    (hProper : ∀ i : ι,
      IsProperMorphismDMStacks (hPiece i) hX ((partition.piece i).inclusionOver Xₛ))
    {G : GlobalTwoTermPresentation (Xₛ).X hX.1 E}
    (P : ∀ i : ι, ConePresentationPackage (F := F) (hF := hF) (hStk := hStk) site hX v E Ecal cone model G
      ((partition.piece i).toStackOver Xₛ) (hPiece i) ((partition.piece i).inclusionOver Xₛ))
    (k : ℤ) :
    conePartitionZeroSectionClass (K := K) (F := F) (hF := hF) (hStk := hStk) site hX v E
      (Ecal := Ecal) (cone := cone) (model := model) partition hPiece hProper (G := G) P k =
      ∑ i : ι,
        let pkg := P i
        chowProperPushforward K k (hPiece i) hX
          ((partition.piece i).inclusionOver Xₛ) (hProper i)
          (coneChartZeroSectionClass (K := K) ((partition.piece i).toStackOver Xₛ)
            (hPiece i) pkg.r pkg.module pkg.bundle pkg.hV pkg.hf pkg.hr pkg.CG k) := by
  rfl

end HodgeAtoms.Stack
