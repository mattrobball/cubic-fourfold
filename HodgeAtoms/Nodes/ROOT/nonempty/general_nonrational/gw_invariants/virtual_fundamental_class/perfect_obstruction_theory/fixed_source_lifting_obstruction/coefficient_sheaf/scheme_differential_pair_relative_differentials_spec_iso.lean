module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import all TauCeti.AlgebraicGeometry.Modules.Differentials.Restriction
import all TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».sheaf_pullback_local_predicate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open PresheafOfModulesOfCommRing

namespace HodgeAtoms.Stack

universe u

section K

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of R))]

/-- Auxiliary key vanishing: the universal `R`-derivation of `Y` kills every
inverse-image structure function of the structure morphism `Y → Spec R`. -/
private theorem specVanishAux (T : (Opens Y)ᵒᵖ)
    (s : ((TopCat.Sheaf.pullback CommRingCat.{u} (Y ↘ Spec (CommRingCat.of R)).base).obj
      (Spec (CommRingCat.of R)).sheaf).obj.obj T) :
    (Y.universalDerivation R).d (X := T)
      ((((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
        (Y ↘ Spec (CommRingCat.of R)).base).homEquiv
        (Spec (CommRingCat.of R)).sheaf Y.sheaf).symm ⟨(Y ↘ Spec (CommRingCat.of R)).c⟩).hom.app
        T s) = 0 := by
  let η := Y.universalDerivation R
  -- The predicate: the universal derivation vanishes on `a`.
  let PP : ∀ (T₀ : (Opens Y)ᵒᵖ), Y.sheaf.obj.obj T₀ → Prop :=
    fun T₀ a => η.d (X := T₀) a = 0
  have hzero : ∀ T₀, PP T₀ 0 := fun T₀ => map_zero (η.d (X := T₀))
  have hone : ∀ T₀, PP T₀ 1 := fun T₀ => PresheafOfModulesOfCommRing.Derivation.d_one η T₀
  have hadd : ∀ T₀ a b, PP T₀ a → PP T₀ b → PP T₀ (a + b) := by
    intro T₀ a b ha hb
    simp only [PP] at *
    rw [map_add, ha, hb, add_zero]
  have hneg : ∀ T₀ a, PP T₀ a → PP T₀ (-a) := by
    intro T₀ a ha
    simp only [PP] at *
    rw [map_neg, ha, neg_zero]
  have hmul : ∀ T₀ a b, PP T₀ a → PP T₀ b → PP T₀ (a * b) := by
    intro T₀ a b ha hb
    simp only [PP] at *
    rw [η.d_mul, ha, hb, smul_zero, smul_zero, add_zero]
  have hres : ∀ {T₀ T₁ : (Opens Y)ᵒᵖ} (i : T₀ ⟶ T₁) (a), PP T₀ a → PP T₁ (Y.sheaf.obj.map i a) := by
    intro T₀ T₁ i a ha
    simp only [PP] at *
    change η.d (Y.presheaf.map i a) = 0
    rw [η.d_map, ha]
    exact map_zero _
  have hloc : ∀ {ι : Type u} (U : ι → Opens Y) (s₀ : Y.sheaf.obj.obj (op (iSup U))),
      (∀ i, PP (op (U i)) (Y.sheaf.obj.map (Opens.leISup U i).op s₀)) → PP (op (iSup U)) s₀ := by
    intro ι U s₀ hs
    simp only [PP] at *
    let Fs : TopCat.Sheaf AddCommGrpCat.{u} Y :=
      ⟨(Y.relativeDifferentials R).val.presheaf, (Y.relativeDifferentials R).isSheaf⟩
    refine Fs.eq_of_locally_eq U _ 0 (fun i => ?_)
    change (Y.relativeDifferentials R).val.map (Opens.leISup U i).op (η.d s₀) =
      (Y.relativeDifferentials R).val.map (Opens.leISup U i).op 0
    rw [map_zero]
    exact (η.d_map (Opens.leISup U i).op s₀).symm.trans (hs i)
  -- The vanishing on the base structure map.
  let cTop : (Spec (CommRingCat.of R)).sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat.{u} (Y ↘ Spec (CommRingCat.of R)).base).obj Y.sheaf := ⟨(Y ↘ Spec (CommRingCat.of R)).c⟩
  -- (the `IsOver` instance for the structure morphism is automatic)
  let z : ((Scheme.Modules.pushforward (Y ↘ Spec (CommRingCat.of R))).obj
    (Y.relativeDifferentials R)).Derivation R :=
    { d := 0
      d_mul := by intros; simp
      d_map := by intros; exact (map_zero _).symm
      d_app := by intros; simp }
  have hpush0 : pushforwardDerivation R (Y ↘ Spec (CommRingCat.of R)) η = z := by
    apply TauCeti.AlgebraicGeometry.Scheme.Modules.Derivation.Spec_ext (R := R)
      (A := CommRingCat.of R)
    intro a
    have h1 := (pushforwardDerivation R (Y ↘ Spec (CommRingCat.of R)) η).d_app (X := op ⊤) a
    rw [TauCeti.AlgebraicGeometry.Scheme.baseRingToStructurePresheaf_Spec_app_apply] at h1
    simpa [z] using h1
  have hh : ∀ (T₀ : (Opens (Spec (CommRingCat.of R)))ᵒᵖ)
      (g : (Spec (CommRingCat.of R)).sheaf.obj.obj T₀),
      PP (op ((Opens.map (Y ↘ Spec (CommRingCat.of R)).base).obj T₀.unop)) (cTop.hom.app T₀ g) := by
    intro T₀ g
    simp only [PP]
    exact congrArg (fun d => d.d (X := T₀) g) hpush0
  exact HodgeAtoms.spec_kTrick_proj Y.sheaf PP hzero hone hadd hneg hmul hres hloc
    (Y ↘ Spec (CommRingCat.of R)).base (Spec (CommRingCat.of R)).sheaf cTop hh T s

end K

/-- The differential sheaf of a morphism to an affine base is isomorphic to the usual sheaf of
relative differentials over its coordinate ring. -/
@[blueprint "scheme_differential_pair_relative_differentials_spec_iso"]
theorem schemeDifferentialPair_relativeDifferentials_specIso
    {R : Type u} [CommRing R] {Y : Scheme.{u}}
    [Y.Over (Spec (CommRingCat.of R))] :
    Nonempty ((HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).1 ≅
      Y.relativeDifferentials R) := by
  let p := Y ↘ Spec (CommRingCat.of R)
  let η := Y.universalDerivation R
  set α := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} (Y ↘ Spec (CommRingCat.of R)).base).homEquiv
      (Spec (CommRingCat.of R)).sheaf Y.sheaf).symm ⟨(Y ↘ Spec (CommRingCat.of R)).c⟩ with hα
  have hvanish : ∀ (T : (Opens Y)ᵒᵖ)
      (s : ((TopCat.Sheaf.pullback CommRingCat.{u} (Y ↘ Spec (CommRingCat.of R)).base).obj
        (Spec (CommRingCat.of R)).sheaf).obj.obj T),
      η.d (X := T) (α.hom.app T s) = 0 := specVanishAux
  -- The universal derivation seen as a derivation relative to the inverse image structure map.
  let ηAsα : Derivation' (Y.relativeDifferentials R).val α.hom :=
    { d := η.d
      d_mul := η.d_mul
      d_map := η.d_map
      d_app {T} s := hvanish T s }
  -- The map from the differential pair sheaf to the relative differentials.
  let g : (HodgeAtoms.schemeDifferentialPair p).1 ⟶ Y.relativeDifferentials R :=
    (Equiv.ofBijective _ (HodgeAtoms.sheafDifferentialPair_universal α
      (Y.relativeDifferentials R))).symm ηAsα
  -- The pair derivation seen as a derivation over `R`.
  -- The inverse image structure map restricted to the top of the base computes the pullback.
  have hunit : ∀ (x : Γ(Spec (CommRingCat.of R), ⊤)),
      α.hom.app (op (p ⁻¹ᵁ ⊤))
        ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (Y ↘ Spec (CommRingCat.of R)).base).unit.app
          (Spec (CommRingCat.of R)).sheaf |>.hom.app (op ⊤) x) = p.app ⊤ x := by
    intro x
    have hhom := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (Y ↘ Spec (CommRingCat.of R)).base).homEquiv_unit
      (X := (Spec (CommRingCat.of R)).sheaf) (Y := Y.sheaf) α
    rw [hα, Equiv.apply_symm_apply] at hhom
    have h2 := congrArg (fun f => f.hom.app (op ⊤) x) hhom
    exact h2.symm
  have hun : ∀ (x : Γ(Spec (CommRingCat.of R), ⊤)),
      (HodgeAtoms.schemeDifferentialPair p).2.d (p.app ⊤ x) = 0 := by
    intro x
    rw [← hunit x]
    exact (HodgeAtoms.schemeDifferentialPair p).2.d_app _
  let dOf : (show Y.Modules from (HodgeAtoms.schemeDifferentialPair p).1).Derivation R :=
    { d := (HodgeAtoms.schemeDifferentialPair p).2.d
      d_mul := (HodgeAtoms.schemeDifferentialPair p).2.d_mul
      d_map := (HodgeAtoms.schemeDifferentialPair p).2.d_map
      d_app := by
        intro T r
        rw [Scheme.baseRingToStructurePresheaf_app]
        erw [(HodgeAtoms.schemeDifferentialPair p).2.d_map]
        show (HodgeAtoms.schemeDifferentialPair p).1.val.map (Opens.leTop T.unop).op
            ((HodgeAtoms.schemeDifferentialPair p).2.d
              (AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections R Y r)) = 0
        rw [AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections_apply]
        have hx : ∀ (r : R), (HodgeAtoms.schemeDifferentialPair p).2.d
            ((Y ↘ Spec (CommRingCat.of R)).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) = 0 :=
          fun r => hun ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)
        rw [hx]
        exact map_zero _ }
  let f : Y.relativeDifferentials R ⟶ (HodgeAtoms.schemeDifferentialPair p).1 :=
    (Scheme.relativeDifferentialsHomEquiv R Y (show Y.Modules from
      (HodgeAtoms.schemeDifferentialPair p).1)).symm dOf
  -- `(η.postcomp f.val) = dOf`: the map `f` corresponds to the pair derivation.
  have eq1 : η.postcomp f.val = dOf := by
    rw [← Scheme.relativeDifferentialsHomEquiv_apply R Y f]
    exact Equiv.apply_symm_apply _ dOf
  -- The map `g` corresponds to `η` seen over the inverse image.
  have eq2 : (HodgeAtoms.schemeDifferentialPair p).2.postcomp g.val = ηAsα :=
    Equiv.ofBijective_apply_symm_apply _ (HodgeAtoms.sheafDifferentialPair_universal α
      (Y.relativeDifferentials R)) ηAsα
  have hA' : ∀ (U : (Opens Y)ᵒᵖ) (b), f.val.app U (η.d b) =
      (HodgeAtoms.schemeDifferentialPair p).2.d b :=
    fun U b => PresheafOfModulesOfCommRing.Derivation.congr_d eq1 b
  refine ⟨⟨g, f, ?_, ?_⟩⟩
  · apply (HodgeAtoms.sheafDifferentialPair_universal α (show Y.Modules from
      (HodgeAtoms.schemeDifferentialPair p).1)).injective
    show (HodgeAtoms.schemeDifferentialPair p).2.postcomp ((g ≫ f).val) =
      (HodgeAtoms.schemeDifferentialPair p).2.postcomp
        (((𝟙 (HodgeAtoms.schemeDifferentialPair p).1) :
          (HodgeAtoms.schemeDifferentialPair p).1 ⟶ (HodgeAtoms.schemeDifferentialPair p).1).val)
    have hv : (g ≫ f).val = g.val ≫ f.val := rfl
    rw [hv, PresheafOfModulesOfCommRing.Derivation.postcomp_comp, eq2]
    ext U b
    show f.val.app U (η.d b) = (HodgeAtoms.schemeDifferentialPair p).2.d b
    exact hA' U b
  · apply Scheme.relativeDifferentials_hom_ext R Y
    intro U a
    have hA : f.val.app U (η.d a) = (HodgeAtoms.schemeDifferentialPair p).2.d a :=
      PresheafOfModulesOfCommRing.Derivation.congr_d eq1 a
    have hB : g.val.app U ((HodgeAtoms.schemeDifferentialPair p).2.d a) = η.d a :=
      PresheafOfModulesOfCommRing.Derivation.congr_d eq2 a
    calc (f ≫ g).val.app U (η.d a)
        = g.val.app U (f.val.app U (η.d a)) := rfl
      _ = η.d a := by rw [hA, hB]
      _ = ((𝟙 (Y.relativeDifferentials R)) : Y.relativeDifferentials R ⟶ Y.relativeDifferentials R).val.app U
        (η.d a) := by rfl

end HodgeAtoms.Stack
