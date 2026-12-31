module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_sigma
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_pushout
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

private theorem chartOfIsoPullback {T U : Scheme.{0}} {n : ℕ} {A : MarkedCurveFamily T n}
    {u : U ⟶ T} {X : PointedPrestableFamily U n}
    {c : pullback A.space.hom.hom (yoneda.map u) ≅ yoneda.obj X.total} (h : IsCurveChart A u X c) :
    IsPullback (c.inv ≫ pullback.fst _ _) (yoneda.map X.toBase) A.space.hom.hom (yoneda.map u) :=
  (IsPullback.of_hasPullback _ _).of_iso c (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simpa using h.toBase.symm) (by simp) (by simp)

private theorem chartSigmaExt {I : Type} {X : I → Scheme.{0}} {F : SchemePresheaf.{0}}
    (hf : IsAlgebraicSpace F) {a b : yoneda.obj (∐ X) ⟶ F}
    (h : ∀ i, yoneda.map (Sigma.ι X i) ≫ a = yoneda.map (Sigma.ι X i) ≫ b) : a = b := by
  obtain ⟨c, -, hc⟩ := glueSigma_exists_unique hf X (fun i => yoneda.map (Sigma.ι X i) ≫ b)
  exact (hc a h).trans (hc b (fun _ => rfl)).symm

/-- One étale surjective change of base presents both components and the glued curve by
schemes, with the two maps of schemes and the common section inducing the prescribed maps. -/
theorem nodeChartUnion {T : Scheme.{0}} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {e : OneNodeMarks i₁ i₂ ≃ Fin k} {A₁ : MarkedCurveFamily T n₁} {A₂ : MarkedCurveFamily T n₂}
    {A : MarkedCurveFamily T k} (G : OneNodeCurveGlued i₁ i₂ e A₁ A₂ A) :
    ∃ (U X Y P : Scheme.{0}) (u : U ⟶ T) (x : X ⟶ U) (y : Y ⟶ U) (p : P ⟶ U)
      (a : U ⟶ X) (b : U ⟶ Y) (l : X ⟶ P) (r : Y ⟶ P)
      (f : yoneda.obj X ⟶ A₁.space.left.obj) (g : yoneda.obj Y ⟶ A₂.space.left.obj)
      (h : yoneda.obj P ⟶ A.space.left.obj),
      Etale u ∧ Surjective u ∧ IsClosedImmersion a ∧ IsClosedImmersion b ∧
      IsClosedImmersion l ∧ IsClosedImmersion r ∧ IsPushout a b l r ∧
      a ≫ x = 𝟙 U ∧ l ≫ p = x ∧ r ≫ p = y ∧
      IsPullback f (yoneda.map x) A₁.space.hom.hom (yoneda.map u) ∧
      IsPullback g (yoneda.map y) A₂.space.hom.hom (yoneda.map u) ∧
      IsPullback h (yoneda.map p) A.space.hom.hom (yoneda.map u) ∧
      yoneda.map l ≫ h = f ≫ G.left.left.hom ∧ yoneda.map r ≫ h = g ≫ G.right.left.hom ∧
      yoneda.map a ≫ f = yoneda.map u ≫ (A₁.marking i₁).hom := by
  classical
  obtain ⟨V,hV⟩ := G.etaleLocally
  choose X Y P cx cy cp l r hc po hl hr hx hy using hV
  let a := fun i => (X i).marking i₁
  let b := fun i => (Y i).marking i₂
  let x := fun i => (X i).toBase
  let y := fun i => (Y i).toBase
  let p := fun i => (P i).toBase
  obtain ⟨ca,cb,cl,cr,hpo⟩ := nodeChartPushout a b l r po
  obtain ⟨f,hf,ef⟩ := chartSigmaPullback x V.f A₁.space.left.property A₁.space.hom.hom _
    (fun i => chartOfIsoPullback (hc i).1)
  obtain ⟨g,hg,eg⟩ := chartSigmaPullback y V.f A₂.space.left.property A₂.space.hom.hom _
    (fun i => chartOfIsoPullback (hc i).2.1)
  obtain ⟨h,hh,eh⟩ := chartSigmaPullback p V.f A.space.left.property A.space.hom.hom _
    (fun i => chartOfIsoPullback (hc i).2.2)
  refine ⟨_,_,_,_,Sigma.desc V.f,Limits.Sigma.map x,Limits.Sigma.map y,Limits.Sigma.map p,
    Limits.Sigma.map a,Limits.Sigma.map b,Limits.Sigma.map l,Limits.Sigma.map r,f,g,h,
    ?_,?_,ca,cb,cl,cr,hpo,?_,?_,?_,hf,hg,hh,?_,?_,?_⟩
  · exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (fun i => V.map_prop i)
  · constructor
    intro t
    letI : Scheme.JointlySurjective Scheme.etalePrecoverage := by
      unfold Scheme.etalePrecoverage
      infer_instance
    obtain ⟨i,z,hz⟩ := V.exists_eq t
    refine ⟨Sigma.ι V.X i z, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
    exact hz
  · apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_map_assoc, Sigma.ι_map, ← Category.assoc, Category.comp_id]
    simp only [a, x, PointedPrestableFamily.marking_comp_toBase, Category.id_comp]
  · apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_map_assoc, Sigma.ι_map, Sigma.ι_map, ← Category.assoc,
      (hc i).1.map_toBase (hc i).2.2 _ (hx i)]
  · apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_map_assoc, Sigma.ι_map, Sigma.ι_map, ← Category.assoc,
      (hc i).2.1.map_toBase (hc i).2.2 _ (hy i)]
  · apply chartSigmaExt A.space.left.property
    intro i
    rw [← Category.assoc, ← yoneda.map_comp, Sigma.ι_map, yoneda.map_comp, Category.assoc,
      eh, ← Category.assoc (yoneda.map (Sigma.ι _ i)), ef, hl, Category.assoc]
  · apply chartSigmaExt A.space.left.property
    intro i
    rw [← Category.assoc, ← yoneda.map_comp, Sigma.ι_map, yoneda.map_comp, Category.assoc,
      eh, ← Category.assoc (yoneda.map (Sigma.ι _ i)), eg, hr, Category.assoc]
  · apply chartSigmaExt A₁.space.left.property
    intro i
    rw [← Category.assoc, ← yoneda.map_comp, Sigma.ι_map, yoneda.map_comp, Category.assoc,
      ef, ← Category.assoc (yoneda.map (Sigma.ι _ i)), ← yoneda.map_comp, Sigma.ι_comp_desc]
    exact (hc i).1.marking i₁

end HodgeAtoms
