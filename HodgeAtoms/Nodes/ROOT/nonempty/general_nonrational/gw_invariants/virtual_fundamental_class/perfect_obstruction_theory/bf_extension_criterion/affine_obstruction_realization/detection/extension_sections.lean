module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.extension_chart
public section
open CategoryTheory

namespace HodgeAtoms.Stack

universe w u v

theorem affineObstruction_extension_sections
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    {A : Type v} [CommRing A]
    {A₀ O : Sheaf J CommRingCat.{w}} {a : A₀ ⟶ O}
    {M : SheafOfModules.{w}
      ((sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})).obj O)}
    (E : Stacks.Deformation.AlgebraExtension a M)
    {D : Type u} [SmallCategory D] (φ : D ⥤ Cᵒᵖ)
    {T : Cᵒᵖ} (hT : Limits.IsInitial T) (W : D) (k : φ.obj W ⟶ T)
    (K : Sheaf J CommRingCat.{w}) (s : K ⟶ O)
    (e : A ≃+* K.obj.obj T) (d : A ≃+* E.extension.obj.obj T)
    (h : ∀ r, s.hom.app T (e r) = E.reduction.hom.app T (d r))
    (hform : ∀ Y : D,
      letI := ((K.obj.map (hT.to (φ.obj Y))).hom.comp e.toRingHom).toAlgebra
      Algebra.FormallyEtale A (K.obj.obj (φ.obj Y)))
    (hsurj : ∀ Y : D, Function.Surjective (E.reduction.hom.app (φ.obj Y)).hom)
    (hdense : ∀ B : Sheaf J CommRingCat.{w},
      Function.Bijective (fun f : K ⟶ B => φ.whiskerLeft f.hom)) :
    ∃ t : K ⟶ E.extension, t ≫ E.reduction = s ∧ ∀ r, t.hom.app T (e r) = d r := by
  let res (P : Sheaf J CommRingCat.{w}) (Y : D) := P.obj.map (hT.to (φ.obj Y))
  have nat (P : Sheaf J CommRingCat.{w}) {Y Z : D} (g : Y ⟶ Z) (r : P.obj.obj T) :
      P.obj.map (φ.map g) (res P Y r) = res P Z r := by
    have he : res P Y ≫ P.obj.map (φ.map g) = res P Z := by
      unfold res
      rw [← P.obj.map_comp, hT.hom_ext (hT.to (φ.obj Y) ≫ φ.map g) (hT.to (φ.obj Z))]
    exact ConcreteCategory.congr_hom he r
  let _ : ∀ Y : D, Algebra A (K.obj.obj (φ.obj Y)) := fun Y =>
    ((res K Y).hom.comp e.toRingHom).toAlgebra
  let _ : ∀ Y : D, Algebra A (E.extension.obj.obj (φ.obj Y)) := fun Y =>
    ((res E.extension Y).hom.comp d.toRingHom).toAlgebra
  let _ : ∀ Y : D, Algebra A (O.obj.obj (φ.obj Y)) := fun Y =>
    ((res O Y).hom.comp ((s.hom.app T).hom.comp e.toRingHom)).toAlgebra
  have : ∀ Y : D, Algebra.FormallyEtale A (K.obj.obj (φ.obj Y)) := hform
  have hred (Y : D) (r : A) :
      E.reduction.hom.app (φ.obj Y) (res E.extension Y (d r)) =
        res O Y (s.hom.app T (e r)) := by
    rw [h]
    exact ConcreteCategory.congr_hom (E.reduction.hom.naturality (hT.to (φ.obj Y))) (d r)
  obtain ⟨a, ha, hb⟩ := affineObstruction_extension_chart (A := A) E φ hred hsurj
    (fun g r => nat E.extension g (d r)) (fun g r => nat O g (s.hom.app T (e r)))
    K.obj (fun g r => nat K g (e r)) s.hom
    (fun Y r => ConcreteCategory.congr_hom (s.hom.naturality (hT.to (φ.obj Y))) (e r))
  obtain ⟨t, ht⟩ := (hdense E.extension).2 a
  change φ.whiskerLeft t.hom = a at ht
  refine ⟨t, (hdense O).1 ?_, ?_⟩
  · rw [← ht] at ha
    exact ha
  · intro r
    rw [← ht] at hb
    have hc : t.hom.app (φ.obj W) (res K W (e r)) = res E.extension W (d r) := hb W r
    have hr (P : Sheaf J CommRingCat.{w}) : res P W ≫ P.obj.map k = 𝟙 _ := by
      unfold res
      rw [← P.obj.map_comp, hT.hom_ext (hT.to (φ.obj W) ≫ k) (𝟙 T), P.obj.map_id]
    have h1 : K.obj.map k (res K W (e r)) = e r := ConcreteCategory.congr_hom (hr K) (e r)
    rw [← h1]
    exact (ConcreteCategory.congr_hom (t.hom.naturality k) (res K W (e r))).trans
      ((congrArg (fun z => E.extension.obj.map k z) hc).trans
        (ConcreteCategory.congr_hom (hr E.extension) (d r)))

end HodgeAtoms.Stack
