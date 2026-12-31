module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.chow.principal_divisor_degree_zero
import HodgeAtoms.Nodes.def.chow.pushforward_div_norm.fibre
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import TauCeti.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.RingTheory.OrderOfVanishing

/-!
# The degree of a principal divisor on the generic fibre

Let `π : V ⟶ T` be a proper dominant morphism of integral schemes, `V` locally Noetherian, such
that the function field extension `K(T) ⊆ K(V)` has transcendence degree one, and let `η` be the
generic point of `T`. The generic fibre `V_η = V ×_T Spec κ(η)` is then an integral proper curve
over `κ(η)`, its inclusion into `V` is an isomorphism on local rings, so for a nonzero rational
function `r` on `V` the degree over `κ(η)` of `div(r|_{V_η})` (zero by Stacks 02RU) is

  `∑_{x ↦ η} ord_x(r) · [κ(x) : κ(η)] = 0`.

This is the step of Stacks 02S2 (Lemma 42.20.3) where the image of a subvariety drops in
dimension.

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardPrincipal/GenericFibre.lean, Apache-2.0.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits Order

universe u

namespace HodgeAtoms.AlgebraicCycle

/-- A flat morphism that is surjective on stalks is an isomorphism on every local ring: a flat
local homomorphism of local rings is faithfully flat, hence injective. -/
theorem isIso_stalkMap_of_flat_of_surjectiveOnStalks {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    [SurjectiveOnStalks f] (x : X) : IsIso (f.stalkMap x) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  let _ : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := Y.presheaf.stalk (f x))
    (B := X.presheaf.stalk x)
  exact ⟨FaithfulSMul.algebraMap_injective _ _, SurjectiveOnStalks.stalkMap_surjective f x⟩

/-- For a morphism `f : X ⟶ Y` to an integral scheme, the inclusion of the generic fibre
`X_η ⟶ X` is an isomorphism on every local ring. -/
theorem isIso_stalkMap_fiberι_genericPoint {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.IsIntegral Y]
    (z : f.fiber (genericPoint Y)) : IsIso ((f.fiberι (genericPoint Y)).stalkMap z) := by
  have : Flat (Y.fromSpecResidueField (genericPoint Y)) := by
    refine Flat.of_stalkMap _ fun x ↦ RingHom.Flat.of_isField ?_ _
    rw [Scheme.fromSpecResidueField_apply]
    exact Field.toIsField Y.functionField
  have : Flat (f.fiberι (genericPoint Y)) :=
    inferInstanceAs (Flat (pullback.fst f (Y.fromSpecResidueField (genericPoint Y))))
  exact isIso_stalkMap_of_flat_of_surjectiveOnStalks _ z

/-- The generic fibre of a dominant morphism of integral schemes is integral. -/
theorem isIntegral_fiber_genericPoint {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] [IsDominant f] : AlgebraicGeometry.IsIntegral (f.fiber (genericPoint Y)) := by
  have hred : AlgebraicGeometry.IsReduced (f.fiber (genericPoint Y)) := by
    refine @isReduced_of_isReduced_stalk _ fun z ↦ ?_
    have _ := isIso_stalkMap_fiberι_genericPoint f z
    let e := (asIso ((f.fiberι (genericPoint Y)).stalkMap z)).commRingCatIsoToRingEquiv
    refine ⟨fun x hx ↦ ?_⟩
    have h0 := _root_.IsReduced.eq_zero (e.symm x) (hx.map e.symm.toRingHom)
    simpa using congrArg e h0
  let z₀ : f.fiber (genericPoint Y) :=
    (f.fiberHomeo (genericPoint Y)).symm ⟨genericPoint X, f.genericPoint_eq_of_isDominant⟩
  have hz₀ : f.fiberι (genericPoint Y) z₀ = genericPoint X := f.fiberι_fiberHomeo_symm _ _
  have hsp : ∀ z, z₀ ⤳ z := fun z ↦
    ((f.fiberι (genericPoint Y)).isEmbedding.isInducing.specializes_iff).mp
      (by rw [hz₀]; exact genericPoint_specializes _)
  have : IrreducibleSpace (f.fiber (genericPoint Y)) :=
    { toNonempty := ⟨z₀⟩
      toPreirreducibleSpace := ⟨by
        rintro u v hu hv ⟨a, -, hau⟩ ⟨b, -, hbv⟩
        exact ⟨z₀, Set.mem_univ _, (hsp a).mem_open hu hau, (hsp b).mem_open hv hbv⟩⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- **The degree of a principal divisor on the generic fibre vanishes** (a step of Stacks 02S2).
Let `π : V ⟶ T` be a proper dominant morphism of integral schemes with `V` locally Noetherian,
such that the function field `κ(ξ)` of `V` (the residue field at its generic point `ξ`) has
transcendence degree one over the residue field `κ(η)` of `T` at `η = π(ξ)`, the generic point of
`T`. For a nonzero rational function `r` on `V`,
`∑_{x ∈ π⁻¹(η)} ord_x(r) · [κ(x) : κ(η)] = 0`. -/
@[blueprint "def.chow.generic_fibre_degree_zero"]
theorem finsum_ord_mul_residueDegree_genericPoint_eq_zero {V T : Scheme.{u}}
    [AlgebraicGeometry.IsIntegral V] [AlgebraicGeometry.IsIntegral T] [IsLocallyNoetherian V]
    (π : V ⟶ T) [IsProper π] [IsDominant π]
    (htr : letI : Algebra (T.residueField (π (genericPoint V))) (V.residueField (genericPoint V)) :=
        (π.residueFieldMap (genericPoint V)).hom.toAlgebra
      Algebra.trdeg (T.residueField (π (genericPoint V))) (V.residueField (genericPoint V)) = 1)
    (r : V.functionFieldˣ) :
    ∑ᶠ x ∈ π ⁻¹' {genericPoint T}, V.ord (r : V.functionField) x * (π.residueDegree x : ℤ) = 0 := by
  classical
  set η := genericPoint T with hη
  let K : Type u := T.residueField η
  let F : Scheme.{u} := π.fiber η
  let ι : F ⟶ V := π.fiberι η
  let c : F ⟶ Spec (.of K) := π.fiberToSpecResidueField η
  have hfac : ι ≫ π = c ≫ T.fromSpecResidueField η := π.fiber_fac η
  have hcp : IsProper c := inferInstanceAs (IsProper (pullback.snd π (T.fromSpecResidueField η)))
  have : AlgebraicGeometry.IsIntegral F := isIntegral_fiber_genericPoint π
  have hst : ∀ z, IsIso (ι.stalkMap z) := isIso_stalkMap_fiberι_genericPoint π
  let : F.Over (Spec (.of K)) := ⟨c⟩
  have : IsProper (F ↘ Spec (.of K)) := hcp
  have : IsLocallyNoetherian F := LocallyOfFiniteType.isLocallyNoetherian c
  -- The point of the generic fibre over the generic point of `V`.
  let z₀ : F := (π.fiberHomeo η).symm ⟨genericPoint V, π.genericPoint_eq_of_isDominant⟩
  have hz₀ : ι z₀ = genericPoint V := π.fiberι_fiberHomeo_symm _ _
  have : IsDominant ι := by
    refine ⟨denseRange_iff_closure_range.mpr (Set.eq_univ_of_forall fun x ↦ ?_)⟩
    have hmono := closure_mono (show ({genericPoint V} : Set V) ⊆ Set.range ι by
      rintro y rfl
      exact ⟨z₀, hz₀⟩)
    rw [genericPoint_closure V] at hmono
    exact hmono (Set.mem_univ x)
  have hdim : topologicalKrullDim F = 1 := by
    -- Transcendence degrees of residue field extensions are additive along composites.
    have Rcomp : ∀ {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : A),
        @Algebra.trdeg (C.residueField ((f ≫ g) x)) (A.residueField x) _ _
            ((f ≫ g).residueFieldMap x).hom.toAlgebra =
          @Algebra.trdeg (C.residueField (g (f x))) (B.residueField (f x)) _ _
            (g.residueFieldMap (f x)).hom.toAlgebra +
          @Algebra.trdeg (B.residueField (f x)) (A.residueField x) _ _
            (f.residueFieldMap x).hom.toAlgebra := by
      intro A B C f g x
      let _ : Algebra (C.residueField (g (f x))) (B.residueField (f x)) :=
        (g.residueFieldMap (f x)).hom.toAlgebra
      let _ : Algebra (B.residueField (f x)) (A.residueField x) :=
        (f.residueFieldMap x).hom.toAlgebra
      let _ : Algebra (C.residueField (g (f x))) (A.residueField x) :=
        ((f ≫ g).residueFieldMap x).hom.toAlgebra
      have _ : IsScalarTower (C.residueField (g (f x))) (B.residueField (f x))
          (A.residueField x) := IsScalarTower.of_algebraMap_eq fun a ↦
        congrArg (fun φ : C.residueField (g (f x)) →+* A.residueField x ↦ φ a)
          (congrArg CommRingCat.Hom.hom (Scheme.residueFieldMap_comp f g x))
      have _ : FaithfulSMul (C.residueField (g (f x))) (B.residueField (f x)) :=
        (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
      have _ : FaithfulSMul (B.residueField (f x)) (A.residueField x) :=
        (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
      exact (trdeg_add_eq (C.residueField (g (f x))) (B.residueField (f x))
        (A := A.residueField x)).symm
    -- A morphism surjective on stalks has residue extensions of transcendence degree zero.
    have Rzero : ∀ {A B : Scheme.{u}} (f : A ⟶ B) [SurjectiveOnStalks f] (x : A),
        @Algebra.trdeg (B.residueField (f x)) (A.residueField x) _ _
          (f.residueFieldMap x).hom.toAlgebra = 0 := by
      intro A B f _ x
      let _ : Algebra (B.residueField (f x)) (A.residueField x) :=
        (f.residueFieldMap x).hom.toAlgebra
      have := (AlgebraicGeometry.Scheme.Hom.isIso_residueFieldMap_of_surjectiveOnStalks f) x
      have : Algebra.IsIntegral (B.residueField (f x)) (A.residueField x) :=
        Algebra.isIntegral_of_surjective (by
          rw [RingHom.algebraMap_toAlgebra]
          exact (ConcreteCategory.bijective_of_isIso (f.residueFieldMap x)).2)
      exact trdeg_eq_zero
    set ζ := genericPoint F with hζ
    have hιζ : ι ζ = genericPoint V := ι.genericPoint_eq_of_isDominant
    have e1 := Rcomp ι π ζ
    rw [hfac, Rcomp c (T.fromSpecResidueField η) ζ] at e1
    erw [Rzero (T.fromSpecResidueField η) (c ζ)] at e1
    rw [Rzero ι ζ, zero_add, add_zero, hιζ, htr] at e1
    -- Over `K`, the dimension of `F` is the transcendence degree of `κ(ζ)` over `K`.
    let : (Spec (.of K)).Over (Spec (.of K)) := ⟨𝟙 _⟩
    have : c.IsOver (Spec (.of K)) := ⟨Category.comp_id c⟩
    have : LocallyOfFiniteType (Spec (.of K) ↘ Spec (.of K)) :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of K))))
    have : LocallyOfFiniteType (F ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType c)
    have h1 := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim K ζ
    rw [coheight_eq_zero.mpr fun b _ ↦ genericPoint_specializes b,
      TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField K ζ] at h1
    have hK : Algebra.trdeg K ((Spec (.of K)).residueField (c ζ)) = 0 := by
      have hh := TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField K (c ζ)
      have h0 : height (c ζ) = 0 :=
        Order.height_eq_zero.mpr fun b _ ↦ le_of_eq (Subsingleton.elim _ _)
      rw [h0] at hh
      have hfin := NormPushforward.trdeg_residueField_lt_aleph0 K (c ζ)
      rcases Cardinal.toNat_eq_zero.mp (by exact_mod_cast hh.symm) with h | h
      · exact h
      · exact absurd hfin (not_lt.mpr h)
    let _ : Algebra ((Spec (.of K)).residueField (c ζ)) (F.residueField ζ) :=
      (c.residueFieldMap ζ).hom.toAlgebra
    have _ : IsScalarTower K ((Spec (.of K)).residueField (c ζ)) (F.residueField ζ) :=
      IsScalarTower.of_algebraMap_eq fun a ↦ (c.residueFieldMap_algebraMap K ζ a).symm
    have _ : FaithfulSMul K ((Spec (.of K)).residueField (c ζ)) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
    have _ : FaithfulSMul ((Spec (.of K)).residueField (c ζ)) (F.residueField ζ) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
    have hadd := trdeg_add_eq K ((Spec (.of K)).residueField (c ζ)) (A := F.residueField ζ)
    rw [hK, zero_add, e1] at hadd
    rw [← hadd] at h1
    simpa using h1.symm
  let g : F.functionFieldˣ := Units.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap ι).hom.toMonoidHom r
  have hord : ∀ z : F, F.ord (g : F.functionField) z = V.ord (r : V.functionField) (ι z) := by
    intro z
    have := hst z
    have hco : coheight (ι z) = coheight z := by
      have h : ((coheight (ι z) : ℕ∞) : WithBot ℕ∞) = ((coheight z : ℕ∞) : WithBot ℕ∞) := by
        rw [← ringKrullDim_stalk_eq_coheight, ← ringKrullDim_stalk_eq_coheight]
        exact Order.krullDim_eq_of_orderIso
          (PrimeSpectrum.comapEquiv (asIso (ι.stalkMap z)).commRingCatIsoToRingEquiv)
      exact_mod_cast h
    show F.ord ((AlgebraicGeometry.Scheme.Hom.functionFieldMap ι).hom (r : V.functionField)) z = _
    by_cases hw : coheight z = 1
    · have hfw : coheight (ι z) = 1 := hco.trans hw
      rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hw, Scheme.ord_eq_ordHom_of_coheight_eq_one hfw]
      congr 2
      have := krullDimLE_of_coheight_le hw.le
      have := krullDimLE_of_coheight_le hfw.le
      exact TauCeti.Ring.ordFrac_map_of_ringEquiv
        (asIso (ι.stalkMap z)).commRingCatIsoToRingEquiv (AlgebraicGeometry.Scheme.Hom.functionFieldMap ι).hom
        (ι.functionFieldMap_algebraMap_stalk z) _
    · rw [Scheme.ord_eq_zero_of_coheight_neq_one hw,
        Scheme.ord_eq_zero_of_coheight_neq_one (by rwa [hco])]
  have hres : ∀ z : F, c.residueDegree z = π.residueDegree (ι z) := by
    intro z
    have h1 : (ι ≫ π).residueDegree z = (c ≫ T.fromSpecResidueField η).residueDegree z := by
      rw [hfac]
    rw [Scheme.Hom.residueDegree_comp, Scheme.Hom.residueDegree_comp,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks ι z,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks (T.fromSpecResidueField η) (c z)] at h1
    simpa using h1.symm
  have hdeg := degree_div_eq_zero K hdim g
  rw [AlgebraicGeometry.AlgebraicCycle.degree_apply] at hdeg
  rw [← π.range_fiberι η, finsum_mem_range ι.isEmbedding.injective]
  refine Eq.trans (finsum_congr fun z ↦ ?_) hdeg
  rw [TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply, hord z, ← hres z]
  change _ = c.residueDegree z • _
  rw [nsmul_eq_mul, mul_comm]

end HodgeAtoms.AlgebraicCycle
