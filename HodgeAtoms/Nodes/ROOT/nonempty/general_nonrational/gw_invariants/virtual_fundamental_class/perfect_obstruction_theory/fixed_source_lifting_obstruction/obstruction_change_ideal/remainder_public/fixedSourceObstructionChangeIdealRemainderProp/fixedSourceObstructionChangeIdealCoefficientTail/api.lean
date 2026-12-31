module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.remainder_public.fixedSourceObstructionChangeIdealRemainderProp.fixedSourceObstructionChangeIdealCoefficientTail
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.remainder_public.fixedSourceObstructionChangeIdealRemainderProp.fixedSourceObstructionChangeIdealCoefficientTail
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.lift_change.evaluation_proofs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.lift_change.class_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.ideal_map
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
public import TauCeti.RingTheory.Extension.SquareZero.Pushout
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import HodgeAtoms.Nodes.def.stack_layer.proper_space_hom
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Data.Sigma.Interval
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.SetTheory.Cardinal.Free

public section

open CategoryTheory Limits MonoidalClosed Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false
set_option maxRecDepth 4096

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (Et X) RingCat)

/-- The coefficient-map and obstruction-class conclusion holds for the pushout of a square-zero extension
along a map of modules: the map of ideals induced by the pushout gives the map of coefficient sheaves.
The interior steps are separate auxiliary lemmas because the kernel would otherwise unfold the pullback
comparisons to match the proofs stored in the definition. -/
theorem fixedSourceObstructionChangeIdealCoefficientTail_pushout
    {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (E : TauCeti.SquareZeroExtension.{u} A R M) (m : M →ₗ[R] N)
    {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of A)) [Smooth q]
    {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (π : X ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of R)))
    (π' : X' ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of E.Ring)))
    (sq : IsPullback j π π' (AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom E.π.toRingHom))))
    (fl : HoldsViaSome @Flat π'.hom)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q =
      π ≫ AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom (algebraMap A R))))
    {Xnew : AlgSpace.{u}}
    (c' : Xnew ⟶ X')
    (πnew : Xnew ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of (E.pushout m).Ring)))
    (baseChange : IsPullback c' πnew π' (AlgSpace.ofScheme.map
      (Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom))))
    (fl' : HoldsViaSome @Flat πnew.hom) :
    let T := Spec (CommRingCat.of R)
    let M₀ := tilde (ModuleCat.of (CommRingCat.of R) M)
    let N₀ := tilde (ModuleCat.of (CommRingCat.of R) N)
    let i := Spec.map (CommRingCat.ofHom E.π.toRingHom)
    let b := Spec.map (CommRingCat.ofHom (algebraMap A E.Ring))
    let E' := E.pushout m
    let i' := Spec.map (CommRingCat.ofHom E'.π.toRingHom)
    let b' := Spec.map (CommRingCat.ofHom (algebraMap A E'.Ring))
    let a' := Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom)
    let hi : IsSquareZeroThickening i := by
      have hfirst : IsFirstOrderThickening i := by
        refine (IsFirstOrderThickening.SpecMap_iff (CommRingCat.ofHom E.π.toRingHom)
          E.π_surjective).2 ?_
        change RingHom.ker E.π * RingHom.ker E.π = ⊥
        simpa [pow_two] using E.sq_ker_π
      exact ⟨hfirst.toIsClosedImmersion, by simpa [pow_two] using hfirst.ker_mul_self⟩
    let hi' : IsSquareZeroThickening i' := by
      have hfirst : IsFirstOrderThickening i' := by
        refine (IsFirstOrderThickening.SpecMap_iff (CommRingCat.ofHom E'.π.toRingHom)
          E'.π_surjective).2 ?_
        change RingHom.ker E'.π * RingHom.ker E'.π = ⊥
        simpa [pow_two] using E'.sq_ker_π
      exact ⟨hfirst.toIsClosedImmersion, by simpa [pow_two] using hfirst.ker_mul_self⟩
    let ha : i' ≫ a' = i := by
      dsimp [i', a', i]
      rw [← Spec.map_comp]
      congr 1
      ext x
      exact E.π_toPushout m x
    let hb : i ≫ b = Spec.map (CommRingCat.ofHom (algebraMap A R)) := by
      dsimp [i, b]
      rw [← Spec.map_comp]
      congr 1
      ext x
      exact E.π.commutes x
    let hb' : i' ≫ b' = Spec.map (CommRingCat.ofHom (algebraMap A R)) := by
      dsimp [i', b']
      rw [← Spec.map_comp]
      congr 1
      ext x
      exact E'.π.commutes x
    let comm : j ≫ π' = (π ≫ AlgSpace.ofScheme.map i') ≫ AlgSpace.ofScheme.map a' := by
      rw [Category.assoc, ← Functor.map_comp, ha, sq.w]
    let jnew := baseChange.lift j (π ≫ AlgSpace.ofScheme.map i') comm
    letI : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    let J := (Scheme.Modules.pullback i).obj i.ker.sheaf
    let Jnew := (Scheme.Modules.pullback i').obj i'.ker.sheaf
    let hJ := Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf
    let hJnew := Scheme.Modules.isQuasicoherent_pullback i' i'.ker.sheaf
    let hf₀ : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b) :=
      hf.trans (congrArg (fun g => π ≫ AlgSpace.ofScheme.map g) hb.symm)
    let hf₁ : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i' ≫ b') :=
      hf.trans (congrArg (fun g => π ≫ AlgSpace.ofScheme.map g) hb'.symm)
    ∀ (sq' : IsPullback jnew π πnew (AlgSpace.ofScheme.map i'))
      (eM : J ≅ M₀) (eN : Jnew ≅ N₀),
      (∀ m : M, ∃ x : Γ(i.ker.sheaf, ⊤),
        (Scheme.ΓSpecIso (CommRingCat.of E.Ring)).hom (i.ker.sheafι.app ⊤ x) = E.ι m ∧
        eM.hom.app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app i.ker.sheaf).app ⊤ x) =
          tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) M) ⊤ m) →
      (∀ n : N, ∃ x : Γ(i'.ker.sheaf, ⊤),
        (Scheme.ΓSpecIso (CommRingCat.of E'.Ring)).hom (i'.ker.sheafι.app ⊤ x) = E'.ι n ∧
        eN.hom.app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction i').unit.app i'.ker.sheaf).app ⊤ x) =
          tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) N) ⊤ n) →
      fixedSourceObstructionChangeIdealCoefficientTail
        E m q j π π' sq fl f hf hi hi' ha hb hb' jnew πnew sq' fl' eM eN := by
  intro T M₀ N₀ i b E' i' b' a' hi hi' ha hb hb' comm jnew
  have hprojection : jnew ≫ c' = j := baseChange.lift_fst j _ comm
  intro J Jnew hJ hJnew hf₀ hf₁ sq' eM eN hM hN
  have hb₂ : a' ≫ b = b' := by
    dsimp only [a', b, b']
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun g => Spec.map (CommRingCat.ofHom g)) (E.toPushout m).comp_algebraMap
  obtain ⟨k, hk, hv⟩ := fixedSourceObstructionChangeIdealIdealMap E m ha eM eN hM hN
  obtain ⟨φ, hφ, hclass⟩ := fixedSourceObstructionClass_map_of_ideal_map
    (Spec.map (CommRingCat.ofHom E.π.toRingHom)) hi (Spec.map (CommRingCat.ofHom (algebraMap A E.Ring)))
    (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)) hi'
    (Spec.map (CommRingCat.ofHom (algebraMap A (E.pushout m).Ring)))
    (Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom)) ha hb₂ q
    j jnew π π' πnew sq sq' fl fl' f hf₀ hf₁ c' hprojection baseChange.w k hk
  unfold fixedSourceObstructionChangeIdealCoefficientTail
  refine ⟨k, φ, hk, ?_, ?_⟩
  · as_aux_lemma =>
      exact coefficientSheaf_evaluation_congr_proofs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ φ hv hφ
  · as_aux_lemma => exact hclass

end HodgeAtoms.Stack
