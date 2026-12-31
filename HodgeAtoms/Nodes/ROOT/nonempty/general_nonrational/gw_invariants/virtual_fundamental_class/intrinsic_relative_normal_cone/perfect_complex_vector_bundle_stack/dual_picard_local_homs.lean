module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_local_classes_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_local_homs_small
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_complex.api
public import Mathlib.CategoryTheory.Skeletal
public import Mathlib.CategoryTheory.Sites.Sieves.Basic

public section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

/-- A fixed pair of Picard objects admits a small cover with small restriction images on arrows. -/
@[blueprint "dual_picard_local_homs"]
theorem dualPicardLocalHoms
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hDM E)
    (W : AsSmall.{1} F.CoGrothendieck) :
    let P := dmStackDualPicard F hF hStk site hDM v E
    ∀ x y : P.obj ⟨op W⟩,
    ∃ (I : Type) (X : I → AsSmall.{1} F.CoGrothendieck) (f : ∀ i, X i ⟶ W),
      Sieve.ofArrows X f ∈ FlatTopology(F, site) W ∧
      ∀ i, Small.{0} (Set.range (fun φ : x ⟶ y =>
          (P.map (f i).op.toLoc).toFunctor.map φ)) := by
  classical
  dsimp only
  intro x y
  by_cases h : Nonempty (x ⟶ y)
  · obtain ⟨φ⟩ := h
    letI := dmStackDualPicard_isGroupoid F hF hStk site hDM v E W
    letI : IsIso φ := inferInstance
    have hauto :
        ∃ (I : Type) (X : I → AsSmall.{1} F.CoGrothendieck) (f : ∀ i, X i ⟶ W),
          Sieve.ofArrows X f ∈ FlatTopology(F, site) W ∧
          ∀ i, Small.{0} (Set.range (fun ψ : x ⟶ x =>
            ((dmStackDualPicard F hF hStk site hDM v E).map (f i).op.toLoc).toFunctor.map ψ)) := by
      haveI : ∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
      obtain ⟨I, X, f, hcov, hpiece⟩ :=
        dualPicardLocalClasses_compare F hF hStk site hDM v E hE W
      refine ⟨I, X, f, hcov, fun i => ?_⟩
      obtain ⟨_, C, hCz, hCreal, hiso⟩ := hpiece i
      haveI : Small.{0} {a : (dmStackDualPicardA F hF hStk site hDM v E).obj.obj (op (X i)) //
          (dmStackDualPicardδ F hF hStk site hDM v E).hom.app (op (X i)) a = 0} :=
        dualPicardLocalHoms_small F hF hStk site hDM v E (X i) C hCz hCreal hiso
      have hend : ∀ z : (dmStackDualPicard F hF hStk site hDM v E).obj ⟨op (X i)⟩,
          Small.{0} (z ⟶ z) := by
        rw [dmStackDualPicard_eq_picardStackOfComplex]
        exact fun z => HodgeAtoms.Stack.picardStackOfComplex_small_end
          (FlatTopology(F, site)) (dmStackDualPicardRep F hF hStk site hDM v E) (X i) z
      haveI := hend
        ((((dmStackDualPicard F hF hStk site hDM v E).map (f i).op.toLoc).toFunctor).obj x)
      exact small_subset (Set.subset_univ _)
    obtain ⟨I, X, f, hc, hs⟩ := hauto
    refine ⟨I, X, f, hc, ?_⟩
    intro i
    let G := ((dmStackDualPicard F hF hStk site hDM v E).map (f i).op.toLoc).toFunctor
    letI := hs i
    let t : Set.range (fun ψ : x ⟶ x => G.map ψ) →
        Set.range (fun ψ : x ⟶ y => G.map ψ) := fun a =>
      ⟨a.1 ≫ G.map φ, by
        obtain ⟨ψ, hψ⟩ := a.2
        refine ⟨ψ ≫ φ, ?_⟩
        change G.map (ψ ≫ φ) = a.1 ≫ G.map φ
        change G.map ψ = a.1 at hψ
        rw [G.map_comp, hψ]⟩
    apply small_of_surjective (f := t)
    intro b
    obtain ⟨ψ, hψ⟩ := b.2
    refine ⟨⟨G.map (ψ ≫ inv φ), ⟨ψ ≫ inv φ, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    dsimp [t]
    change G.map ψ = b.1 at hψ
    rw [← G.map_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id, hψ]
  · letI : IsEmpty (x ⟶ y) := ⟨fun φ => h ⟨φ⟩⟩
    refine ⟨Unit, (fun _ => W), (fun _ => 𝟙 W), ?_, ?_⟩
    · have heq : Sieve.ofArrows (fun _ : Unit => W) (fun _ => 𝟙 W) = ⊤ :=
        Sieve.id_mem_iff_eq_top.mp (Sieve.ofArrows_mk _ _ ())
      rw [heq]
      exact (FlatTopology(F, site)).top_mem W
    · intro i
      apply small_of_injective (f := fun a : Set.range (fun φ : x ⟶ y =>
        ((dmStackDualPicard F hF hStk site hDM v E).map (𝟙 W).op.toLoc).toFunctor.map φ) =>
          (False.elim (by obtain ⟨φ, _⟩ := a.2; exact isEmptyElim φ) : PEmpty))
      intro a b hab
      obtain ⟨φ, _⟩ := a.2
      exact isEmptyElim φ

end HodgeAtoms
