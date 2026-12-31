module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

open AlgebraicGeometry Order CategoryTheory

universe u

namespace HodgeAtoms.Chow

/-- The residue field at the fibre point `f.asFiber x` and the residue field at `x` have the same
transcendence degree over the residue field of `f x`, for the canonical algebra structures. -/
@[blueprint "flat_pullback_fibre_residue_trdeg"]
theorem trdeg_residueField_fiber_eq {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    letI := f.fiberOverSpecResidueField (f x)
    letI : Algebra (Y.residueField (f x)) (X.residueField x) :=
      (f.residueFieldMap x).hom.toAlgebra
    Algebra.trdeg (Y.residueField (f x)) ((f.fiber (f x)).residueField (f.asFiber x))
      = Algebra.trdeg (Y.residueField (f x)) (X.residueField x) := by
  let := f.fiberOverSpecResidueField (f x)
  let : Algebra (Y.residueField (f x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  let F := f.fiber (f x)
  let z := f.asFiber x
  let localRing : IsLocalRing (X.residueField x) :=
    inferInstanceAs (IsLocalRing (IsLocalRing.ResidueField (X.presheaf.stalk x)))
  have : IsLocalHom (Scheme.stalkClosedPointTo (f.asFiberHom x)).hom :=
    @Scheme.isLocalHom_stalkClosedPointTo (R := X.residueField x) (X := F)
      localRing (f.asFiberHom x)
  let g : F.residueField z ⟶ X.residueField x :=
    (F.residueFieldCongr (f.asFiberHom_apply x (IsLocalRing.closedPoint _)).symm).hom ≫
      F.descResidueField (K := ↥(X.residueField x)) (Scheme.stalkClosedPointTo (f.asFiberHom x))
  have hg_spec : Spec.map g ≫ F.fromSpecResidueField z = f.asFiberHom x := by
    dsimp [g, F, z]
    rw [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField,
      Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField]
  have hg_alg : CommRingCat.ofHom
      (algebraMap (Y.residueField (f x)) (F.residueField z)) ≫ g = f.residueFieldMap x := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← Scheme.fromSpecResidueField_comp_over, ← Category.assoc, hg_spec]
    exact f.asFiberHom_fiberToSpecResidueField x
  let gAlg : F.residueField z →ₐ[Y.residueField (f x)] X.residueField x :=
    { toRingHom := g.hom
      commutes' := fun c => congr($hg_alg c) }
  let h : X.residueField x ⟶ F.residueField z :=
    (X.residueFieldCongr (f.fiberι_asFiber x).symm).hom ≫ (f.fiberι (f x)).residueFieldMap z
  have hh_spec : Spec.map h ≫ X.fromSpecResidueField x =
      F.fromSpecResidueField z ≫ f.fiberι (f x) := by
    dsimp only [h]
    rw [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  have hhg : h ≫ g = 𝟙 (X.residueField x) := by
    apply Spec.map_injective
    rw [← cancel_mono (X.fromSpecResidueField x), Spec.map_id, Category.id_comp, Spec.map_comp,
      Category.assoc, hh_spec, ← Category.assoc, hg_spec, Scheme.Hom.asFiberHom_fiberι]
  have hbij : Function.Bijective gAlg := by
    refine ⟨gAlg.toRingHom.injective, fun a => ⟨h a, ?_⟩⟩
    exact congr($hhg a)
  exact (AlgEquiv.ofBijective gAlg hbij).trdeg_eq

end HodgeAtoms.Chow
