module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Mathlib.Analysis.Complex.Basic

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "G₂" => yonedaGrp.obj T₂

/-- Affine coordinates without a chosen algebra instance. -/
def seidelTorusCoordinates {A : Type} [CommRing A] (s : Spec (.of A) ⟶ S) :
    (G₂).obj (op (Over.mk s)) ≃* (ULift Bool → Aˣ) :=
  letI := (Spec.preimage s).hom.toAlgebra
  let e : (Spec (.of A)).asOver S ≅ Over.mk s :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ s = Spec.map (Spec.preimage s)
      rw [Category.id_comp, Spec.map_preimage])
  ((G₂).mapIso e.op).groupIsoToMulEquiv.trans
    (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := A))

/-- Affine coordinates commute with arbitrary changes of complex base. -/
theorem seidelTorusCoordinates_map {A B : Type} [CommRing A] [CommRing B]
    {s : Spec (.of A) ⟶ S} {t : Spec (.of B) ⟶ S}
    (u : Over.mk t ⟶ Over.mk s) (f : A →+* B)
    (hu : u.left = Spec.map (CommRingCat.ofHom f))
    (x : (G₂).obj (op (Over.mk s))) (i : ULift Bool) :
    (seidelTorusCoordinates t ((G₂).map u.op x) i : B) =
      f (seidelTorusCoordinates s x i) := by
  letI := (Spec.preimage s).hom.toAlgebra
  letI := (Spec.preimage t).hom.toAlgebra
  have he : Spec.preimage s ≫ CommRingCat.ofHom f = Spec.preimage t := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← hu]
    exact Over.w u
  let φ : A →ₐ[ℂ] B := { f with commutes' := fun z => congrArg (fun h => CommRingCat.Hom.hom h z) he }
  let e : (Spec (.of A)).asOver S ≅ Over.mk s :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ s = Spec.map (Spec.preimage s)
      rw [Category.id_comp, Spec.map_preimage])
  let d : (Spec (.of B)).asOver S ≅ Over.mk t :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ t = Spec.map (Spec.preimage t)
      rw [Category.id_comp, Spec.map_preimage])
  let v : (Spec (.of B)).asOver S ⟶ (Spec (.of A)).asOver S :=
    Over.homMk (Spec.map (CommRingCat.ofHom f)) (by
      change Spec.map (CommRingCat.ofHom f) ≫ Spec.map (Spec.preimage s) =
        Spec.map (Spec.preimage t)
      rw [← Spec.map_comp, he])
  let y : Over.mk s ⟶ (T₂).X := x
  have hv : d.hom ≫ u ≫ y = v ≫ e.hom ≫ y := by
    simp only [← Category.assoc]
    congr 1
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ u.left = Spec.map (CommRingCat.ofHom f) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, hu]
  change (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := B)
    (d.hom ≫ u ≫ y) i : B) = _
  rw [hv]
  exact congrArg (fun z : ULift Bool → Bˣ => (z i : B))
    (TauCeti.SplitTorus.schemePointsMulEquiv_mapValue φ (e.hom ≫ y))
end HodgeAtoms
