module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_section_expansion.geometric_transport
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.SmoothAtIso

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Transport `extraMarkFiberDescription` along an isomorphism `u : G₀.curve ≅ G.curve` of
pointed prestable curves compatible with a target isomorphism `e : fY ≅ fY'` over `S`. -/
theorem extraMarkFiberDescription_postcomp_target_iso
    {S fY fY' : Scheme.{0}} {sY : fY ⟶ S} {sY' : fY' ⟶ S} {n : ℕ}
    (F : PrestableMap sY' (n + 1)) (G₀ : PrestableMap sY' n) (G : PrestableMap sY n)
    (e : fY ≅ fY') (he : e.hom ≫ sY' = sY)
    (u : G₀.curve ≅ G.curve) (humap : u.hom.hom ≫ G.map ≫ e.hom = G₀.map)
    (r₀ : F.curve.total ⟶ G₀.curve.total)
    (hb₀ : r₀ ≫ G₀.curve.toBase = F.curve.toBase)
    (δ₀ : S ⟶ G₀.curve.total)
    (hδ₀ : δ₀ ≫ G₀.curve.toBase = 𝟙 S)
    (hdesc : extraMarkFiberDescription (Nat.succ_pos n) F G₀ (Iso.refl fY') r₀ hb₀ δ₀ hδ₀)
    (r : F.curve.total ⟶ G.curve.total) (hr : r = r₀ ≫ u.hom.hom)
    (hb : r ≫ G.curve.toBase = F.curve.toBase)
    (δ : S ⟶ G.curve.total) (hδeq : δ = δ₀ ≫ u.hom.hom)
    (hδ : δ ≫ G.curve.toBase = 𝟙 S) :
    extraMarkFiberDescription (Nat.succ_pos n) F G e r hb δ hδ := by
  subst hr
  subst hδeq
  obtain ⟨-, hmap₀, hmark0₀, hmarks₀, hgeo₀⟩ :=
    (extraMarkFiberDescription_iff (Nat.succ_pos n) F G₀ (Iso.refl fY') r₀ hb₀ δ₀ hδ₀).mp hdesc
  refine (extraMarkFiberDescription_iff (Nat.succ_pos n) F G e
    (r₀ ≫ u.hom.hom) hb (δ₀ ≫ u.hom.hom) hδ).mpr ?_
  refine ⟨he, ?_, ?_, ?_, ?_⟩
  · calc (r₀ ≫ u.hom.hom) ≫ G.map ≫ e.hom
        = r₀ ≫ u.hom.hom ≫ G.map ≫ e.hom := Category.assoc _ _ _
      _ = r₀ ≫ G₀.map := by rw [humap]
      _ = r₀ ≫ G₀.map ≫ (Iso.refl fY').hom := by simp
      _ = F.map := hmap₀
  · rw [← Category.assoc, hmark0₀]
  · intro i
    rw [← Category.assoc, hmarks₀ i, u.hom.marking_comp_hom i]
  · intro K _ _ t
    have hK := hgeo₀ K t
    dsimp only at hK ⊢
    let uT : G₀.curve.pullback t ≅ G.curve.pullback t :=
      (PointedPrestableFamily.pullbackFunctor t).mapIso u
    let ee : (G₀.pullback t).curve.total ≅ (G.pullback t).curve.total :=
      { hom := uT.hom.hom
        inv := uT.inv.hom
        hom_inv_id := congrArg (fun m => m.hom) uT.hom_inv_id
        inv_hom_id := congrArg (fun m => m.hom) uT.inv_hom_id }
    let eeMap : pullback G₀.curve.toBase t ⟶ pullback G.curve.toBase t :=
      pullback.map G₀.curve.toBase t G.curve.toBase t u.hom.hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, u.hom.hom_comp_toBase]) (by simp)
    have hee_hom : ee.hom = eeMap :=
      PointedPrestableFamily.pullbackMap_hom t u.hom
    have heeBase : ee.hom ≫ (G.pullback t).curve.toBase = (G₀.pullback t).curve.toBase :=
      uT.hom.hom_comp_toBase
    have heeMark : ∀ i : Fin n,
        (G₀.pullback t).curve.marking i ≫ ee.hom = (G.pullback t).curve.marking i :=
      uT.hom.marking_comp_hom
    let rₜ₀ : (F.pullback t).curve.total ⟶ (G₀.pullback t).curve.total :=
      pullback.map F.curve.toBase t G₀.curve.toBase t r₀ (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, hb₀]) (by simp)
    let δₜ₀ : Spec (.of K) ⟶ (G₀.pullback t).curve.total :=
      pullback.lift (t ≫ δ₀) (𝟙 _)
        (by rw [Category.assoc, hδ₀, Category.comp_id, Category.id_comp])
    have hrEq :
        pullback.map F.curve.toBase t G.curve.toBase t (r₀ ≫ u.hom.hom) (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, hb]) (by simp) =
        rₜ₀ ≫ ee.hom := by
      rw [hee_hom]
      change pullback.map F.curve.toBase t G.curve.toBase t (r₀ ≫ u.hom.hom) (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, hb]) (by simp) =
        pullback.map F.curve.toBase t G₀.curve.toBase t r₀ (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, hb₀]) (by simp) ≫ eeMap
      apply pullback.hom_ext
      · simp only [eeMap, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      · simp only [eeMap, pullback.map, Category.assoc, pullback.lift_snd,
          Category.comp_id]
    have hδEq :
        pullback.lift (t ≫ δ₀ ≫ u.hom.hom) (𝟙 _)
          (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp]) =
        δₜ₀ ≫ ee.hom := by
      rw [hee_hom]
      change pullback.lift (t ≫ δ₀ ≫ u.hom.hom) (𝟙 _)
          (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp]) =
        pullback.lift (t ≫ δ₀) (𝟙 _)
          (by rw [Category.assoc, hδ₀, Category.comp_id, Category.id_comp]) ≫ eeMap
      apply pullback.hom_ext
      · simp only [eeMap, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      · simp only [eeMap, pullback.map, Category.assoc, pullback.lift_snd,
          Category.comp_id]
    have hsmooth : (G₀.pullback t).curve.toBase.smoothLocus =
        ee.hom ⁻¹ᵁ (G.pullback t).curve.toBase.smoothLocus := by
      have hh := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_iso
        ee (Iso.refl (Spec (.of K)))
        (G₀.pullback t).curve.toBase (G.pullback t).curve.toBase
        (by simpa using heeBase)
      simpa using hh
    rw [hrEq, hδEq]
    refine extraMarkGeometricFiberDescription_postcomp_iso ee heeBase heeMark
      (Fin.cast (by omega) (0 : Fin (n + 1 - 1 + 1)))
      (fun i => Fin.cast (by omega) i.succ) ?_ hK
    intro E Z fE attachments ⟨hf1, hf2⟩
    refine ⟨?_, ?_⟩
    · calc fE ≫ (rₜ₀ ≫ ee.hom)
          = (fE ≫ rₜ₀) ≫ ee.hom := (Category.assoc _ _ _).symm
        _ = (fE ≫ (F.pullback t).curve.toBase ≫ δₜ₀) ≫ ee.hom := congrArg (· ≫ ee.hom) hf1
        _ = fE ≫ (F.pullback t).curve.toBase ≫ (δₜ₀ ≫ ee.hom) := by simp only [Category.assoc]
    · intro hne
      apply hf2
      intro hsm
      apply hne
      have hiff :
          (δₜ₀ ≫ ee.hom) (IsLocalRing.closedPoint K) ∈ (G.pullback t).curve.toBase.smoothLocus ↔
          δₜ₀ (IsLocalRing.closedPoint K) ∈ (G₀.pullback t).curve.toBase.smoothLocus := by
        rw [hsmooth]
        exact Iff.rfl
      exact hiff.mpr hsm

end HodgeAtoms.Stack
