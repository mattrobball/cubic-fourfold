module

public import HodgeAtoms.Nodes.def.stack_layer.marked_curve_family
public import TauCeti.Algebra.DualNumber.Polynomial
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.IntegralPushforwardCylinder
import StacksFrontier.AlgebraicGeometry.Topologies.HTopology.StructureSheafFailure
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

private theorem bigJFixed_dual_chart {K : Type} [Field K] {T : Scheme.{0}} {n : ℕ}
    (P : PointedPrestableFamily T n) (i : Fin n) (s : Spec (.of K) ⟶ T)
    (l : Spec (.of (DualNumber K)) ⟶ P.total)
    (hl : l ≫ P.toBase = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K)) ≫ s)
    (hm : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫ l = s ≫ P.marking i) :
    ∃ (U : Scheme.{0}) (_ : IsAffine U) (p : U ⟶ Spec (.of K)) (_ : Smooth p)
      (a : U ⟶ P.total) (w : Spec (.of (DualNumber K)) ⟶ U),
      w ≫ p = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K)) ∧ w ≫ a = l := by
  let φ := CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom
  have hφ : Surjective (Spec.map φ) := by
    apply Stacks.AlgebraicGeometry.surjective_specMap_of_ker_le_nilradical φ
      (fun x => ⟨TrivSqZeroExt.inl x,rfl⟩)
    intro x hx
    change x.fst = 0 at hx
    exact show IsNilpotent x from ⟨2, by ext <;> simp [pow_two,hx]⟩
  have sub : Set.range l ⊆ Set.range P.toBase.smoothLocus.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := (Spec.map φ).surjective x
    exact P.range_marking_subset_smoothLocus i ⟨s y,congrArg (fun f => f y) hm.symm⟩
  let g := P.toBase.smoothLocus.ι ≫ P.toBase
  let m := IsOpenImmersion.lift P.toBase.smoothLocus.ι l sub
  have hg : Smooth g := inferInstance
  let w := pullback.lift m (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K)))
    (show m ≫ g = _ ≫ s by unfold g m; rw [← Category.assoc, IsOpenImmersion.lift_fac, hl])
  let A := pullback g s
  let x := w ((Spec.map φ) default)
  obtain ⟨j,y,hy⟩ := A.affineCover.exists_eq x
  have ha : Set.range w ⊆ Set.range (A.affineCover.f j) := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨t,rfl⟩ := (Spec.map φ).surjective z
    rw [Subsingleton.elim t default]
    exact ⟨y,hy⟩
  refine ⟨_, inferInstanceAs (IsAffine (A.affineCover.X j)),
    A.affineCover.f j ≫ pullback.snd g s, inferInstance,
    A.affineCover.f j ≫ pullback.fst g s ≫ P.toBase.smoothLocus.ι,
    IsOpenImmersion.lift _ w ha, ?_, ?_⟩
  · rw [← Category.assoc, IsOpenImmersion.lift_fac, pullback.lift_snd]
  · rw [← Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc, pullback.lift_fst,
      IsOpenImmersion.lift_fac]

/-- A tangent vector based at a marking factors through a smooth affine scheme over the field. -/
theorem bigJFixed_marked_smooth {n : ℕ} (R : CommRingCat.{0}) (K : Type) [Field K] [IsAlgClosed K]
    (φ : R ⟶ .of K) (X : MarkedCurveFamily (Spec R) n) (i : Fin n)
    (v : yoneda.obj (Spec (.of (DualNumber K))) ⟶ X.space.left.obj)
    (hv : yoneda.map (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom)) ≫ v =
      yoneda.map (Spec.map φ) ≫ (X.marking i).hom)
    (hb : v ≫ X.space.hom.hom =
      yoneda.map (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K)) ≫ Spec.map φ)) :
    ∃ (U : Scheme.{0}) (_ : IsAffine U) (p : U ⟶ Spec (.of K)) (_ : Smooth p)
      (a : yoneda.obj U ⟶ X.space.left.obj) (w : Spec (.of (DualNumber K)) ⟶ U),
      w ≫ p = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K)) ∧ yoneda.map w ≫ a = v := by
  obtain ⟨𝒰,h⟩ := X.etaleLocally
  change Scheme.Cover (Scheme.precoverage @Etale) (Spec R) at 𝒰
  obtain ⟨j,y,hy⟩ := 𝒰.exists_eq (Spec.map φ default)
  have : Etale (𝒰.f j) := 𝒰.map_prop j
  obtain ⟨s,hs⟩ := Stacks.AlgebraicGeometry.exists_lift_of_etale_of_isAlgClosed (𝒰.f j) (Spec.map φ) y hy
  obtain ⟨P,e,he,hm⟩ := h j
  let r := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K))
  let t := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom)
  have tr : t ≫ r = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
  let a := pullback.lift v (yoneda.map (r ≫ s)) (show v ≫ X.space.hom.hom = _ ≫ yoneda.map (𝒰.f j)
    by rw [hb, ← yoneda.map_comp, Category.assoc, hs])
  let l := yoneda.preimage (a ≫ e.hom)
  have hl : yoneda.map l = a ≫ e.hom := yoneda.map_preimage _
  have lp : l ≫ P.toBase = r ≫ s := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, hl, Category.assoc, he, pullback.lift_snd]
  have lm : t ≫ l = s ≫ P.marking i := by
    apply yoneda.map_injective
    apply (cancel_mono e.inv).mp
    apply pullback.hom_ext
    · simp only [yoneda.map_comp, hl, Category.assoc, Iso.hom_inv_id_assoc, a, pullback.lift_fst, hm]
      rw [← yoneda.map_comp_assoc, hs]
      exact hv
    · have he' := congrArg (e.inv ≫ ·) he.symm
      rw [Iso.inv_hom_id_assoc] at he'
      simp only [Category.assoc, he', ← yoneda.map_comp, lp, P.marking_comp_toBase,
        Category.comp_id]
      rw [← Category.assoc, tr, Category.id_comp]
  obtain ⟨U,hU,p,hp,b,w,hw,hw'⟩ := bigJFixed_dual_chart P i s l lp lm
  refine ⟨U,hU,p,hp,yoneda.map b ≫ e.inv ≫ pullback.fst _ _,w,hw,?_⟩
  rw [← yoneda.map_comp_assoc, hw', hl, Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_fst]

end HodgeAtoms.Stack
