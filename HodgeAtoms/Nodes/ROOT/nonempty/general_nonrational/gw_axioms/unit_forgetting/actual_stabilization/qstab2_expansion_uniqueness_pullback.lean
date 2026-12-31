module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fibre_transport
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import StacksFrontier.AlgebraicGeometry.FibreDimension.AffineComponents

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u


/-- A pullback map of total curves lies over the base between the pulled-back base maps. -/
theorem pullbackMap_comp_toBase_eq {V S T : Scheme.{u}} {q : V ⟶ S} {n m : ℕ}
    {F : PrestableMap q n} {G : PrestableMap q m}
    {ρ : F.curve.total ⟶ G.curve.total} (hρ : ρ ≫ G.curve.toBase = F.curve.toBase)
    (g : T ⟶ S) :
    pullback.map F.curve.toBase g G.curve.toBase g ρ (𝟙 T) (𝟙 S)
        (by simpa using hρ.symm) (by simp) ≫ (G.pullback g).curve.toBase =
      (F.pullback g).curve.toBase := by
  show pullback.map F.curve.toBase g G.curve.toBase g ρ (𝟙 T) (𝟙 S)
      (by simpa using hρ.symm) (by simp) ≫ pullback.snd G.curve.toBase g =
    pullback.snd F.curve.toBase g
  exact pullback.lift_snd _ _ _

/-- The pullback of a forgotten-mark fibre contraction along a map of bases. -/
theorem isForgottenMarkFiberContraction_pullback {V S : Scheme.{u}} {q : V ⟶ S} {n m : ℕ}
    {F : PrestableMap q n} {G : PrestableMap q m} {x : Fin n}
    {ρ : F.curve.total ⟶ G.curve.total} {hρ : ρ ≫ G.curve.toBase = F.curve.toBase}
    (hfiber : IsForgottenMarkFiberContraction F G x ρ hρ) {T : Scheme.{u}} (g : T ⟶ S) :
    IsForgottenMarkFiberContraction (F.pullback g) (G.pullback g) x
      (pullback.map F.curve.toBase g G.curve.toBase g ρ (𝟙 _) (𝟙 _)
        (by simpa using hρ.symm) (by simp))
      (pullbackMap_comp_toBase_eq hρ g) := by
  refine (isForgottenMarkFiberContraction_iff _ _ _ _ _).2 ?_
  intro K _ _ t
  let rho_g : (F.pullback g).curve.total ⟶ (G.pullback g).curve.total :=
    pullback.map F.curve.toBase g G.curve.toBase g ρ (𝟙 T) (𝟙 S)
      (by simpa using hρ.symm) (by simp)
  have hrho_base : rho_g ≫ (G.pullback g).curve.toBase = (F.pullback g).curve.toBase :=
    pullbackMap_comp_toBase_eq hρ g
  let rt : ((F.pullback g).pullback t).curve.total ⟶ ((G.pullback g).pullback t).curve.total :=
    pullback.map (F.pullback g).curve.toBase t (G.pullback g).curve.toBase t rho_g (𝟙 _) (𝟙 _)
      (by simpa using hrho_base.symm) (by simp)
  set rt' : (F.pullback (t ≫ g)).curve.total ⟶ (G.pullback (t ≫ g)).curve.total :=
    pullback.map F.curve.toBase (t ≫ g) G.curve.toBase (t ≫ g) ρ (𝟙 _) (𝟙 _)
      (by simpa using hρ.symm) (by simp) with hrt'
  -- the compatibility of the maps
  have hmap : ((F.pullback g).pullback t).map ≫ (pullbackLeftPullbackSndIso q g t).hom =
      (pullbackLeftPullbackSndIso F.curve.toBase g t).hom ≫ (F.pullback (t ≫ g)).map := by
    have h1 := (PrestableMap.pullbackCompIso F g t).hom.hom_comp_map
    simp only [PrestableMap.pullbackCompIso_hom_curve, PrestableMap.postcomp_map] at h1
    rw [PointedPrestableFamily.pullbackCompIso_hom_hom] at h1
    exact h1.symm
  have hinj : Function.Injective (pullbackLeftPullbackSndIso q g t).hom := by
    intro a b hab
    have h := congrArg (⇑(pullbackLeftPullbackSndIso q g t).inv) hab
    simpa [← Scheme.Hom.comp_apply] using h
  have hnat := pullbackLeftPullbackSndIso_inv_naturality F.curve.toBase G.curve.toBase g t ρ
    (by rw [hρ])
  have hr : rt ≫ (pullbackLeftPullbackSndIso G.curve.toBase g t).hom =
      (pullbackLeftPullbackSndIso F.curve.toBase g t).hom ≫ rt' := by
    have h2 := congrArg (fun k => (pullbackLeftPullbackSndIso F.curve.toBase g t).hom ≫ k) hnat
    rw [Iso.hom_inv_id_assoc] at h2
    have h3 := congrArg (fun k => k ≫ (pullbackLeftPullbackSndIso G.curve.toBase g t).hom) h2
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h3
    exact h3.symm
  have H := (isForgottenMarkFiberContraction_iff _ _ _ _ _).1 hfiber K (t ≫ g)
  have hmaypeg : ((F.pullback g).pullback t).map ≫ (pullbackLeftPullbackSndIso q g t).hom =
      (F.curve.pullbackCompIso g t).hom.hom ≫ (F.pullback (t ≫ g)).map := by
    rw [PointedPrestableFamily.pullbackCompIso_hom_hom]
    exact hmap
  have hrmpeg : rt ≫ (G.curve.pullbackCompIso g t).hom.hom =
      (F.curve.pullbackCompIso g t).hom.hom ≫ rt' := by
    rw [PointedPrestableFamily.pullbackCompIso_hom_hom, PointedPrestableFamily.pullbackCompIso_hom_hom]
    exact hr
  let β : ((G.pullback g).pullback t).curve.total ≅ (G.pullback (t ≫ g)).curve.total :=
    { hom := (G.curve.pullbackCompIso g t).hom.hom
      inv := (G.curve.pullbackCompIso g t).inv.hom
      hom_inv_id := by
        have h := congrArg PointedPrestableFamily.Hom.hom (G.curve.pullbackCompIso g t).hom_inv_id
        exact h
      inv_hom_id := by
        have h := congrArg PointedPrestableFamily.Hom.hom (G.curve.pullbackCompIso g t).inv_hom_id
        exact h }
  exact forgottenMarkFibre_transport x ((F.pullback g).pullback t) (F.pullback (t ≫ g)) rt rt'
    (F.curve.pullbackCompIso g t) (pullbackLeftPullbackSndIso q g t).hom hinj hmaypeg
    β hrmpeg H

end HodgeAtoms
