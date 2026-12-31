module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_class
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_natural
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_rep
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.scheme_change
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_comparison
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_comparison
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_comparison.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_quotient_aut
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import Mathlib.Tactic.Choose

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory CategoryTheory.Pseudofunctor.StrongTrans

namespace HodgeAtoms

open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open MonoidalCategory CartesianMonoidalCategory

open scoped MonObj

set_option backward.isDefEq.respectTransparency false in
/-- The simultaneous presentations of frame atlas sections can be chosen with action over each chart base, equivariant chart changes and product decompositions on charts with atlas lifts. -/
theorem frameAtlasActionsOverBase {S : Scheme.{0}} {M : StackOver S}
    (hM : IsDeligneMumford M.X)
    {T : Over S} [GrpObj T] {a : DmStackGroupAction (G := T) M.X M.toBase}
    {p : SmoothAtlas M.X.toSchPseudofunctor}
    (fr : EquivariantFrameClassifyingMap (M := M) a p)
    {I : Type*} (A : I → Scheme.{0})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (A i)) M.X)
    (hv : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i)) :
    letI := fr.aff
    letI := fr.sm
    let V (i : I) : AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj (A i), v i, hv i⟩
    let O := structureSheafCommRing M.X.toSchPseudofunctor
    let hP := schemeStack_isDeligneMumford p.U
    let φ := inducedEtaleRingedToposMorphism p.map hM hP
    let X := (moduleDirectImage φ).obj (SheafOfModules.unit (ringCatSheaf
      (structureSheafCommRing (schemeStack p.U).toSchPseudofunctor)))
    ∃ (H : Grp (Over S)) (_aff : IsAffineHom H.X.hom) (b : ∀ i, A i ⟶ S)
      (W : I → Over S) (π : ∀ i, W i ⟶ Over.mk (b i)) (_act : ∀ i, ModObj H.X (W i))
      (r : ∀ i, O.obj.obj (op (V i)) ≃+* Γ(A i, ⊤))
      (E : ∀ i, X.val.obj (op (V i)) ≃+ Γ((W i).left, ⊤)),
      (∀ i, IsAffineHom (π i).left) ∧
      (∀ i, γ[H.X,W i] ≫ π i = snd H.X (W i) ≫ π i) ∧
      (∀ i (s : A i ⟶ p.U),
        ((p.map.app ⟨op (A i)⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅
          ((v i).app ⟨op (A i)⟩).toFunctor.obj ⟨⟨𝟙 (A i)⟩⟩) →
        ∃ w : H.X ⊗ Over.mk (b i) ≅ W i, w.hom ≫ π i = snd H.X (Over.mk (b i)) ∧
          @IsModHom _ _ _ _ _ _ H.X _ _ (W i) (TauCeti.freeModObj H.X (Over.mk (b i))) _ w.hom) ∧
      (∀ i (c : (ringCatSheaf O).obj.obj (op (V i))) (x : X.val.obj (op (V i))),
        E i (c • x) = (π i).left.appTop.hom (r i c) * E i x) ∧
      (∀ i x, E i ((moduleDirectImageLaxMonoidalEpsilon φ).val.app (op (V i)) x) =
        (π i).left.appTop.hom (r i x)) ∧
      ∀ i i' (d : V i ⟶ V i'),
        ∃ (u : W i ⟶ W i') (k : Over.mk (b i) ⟶ Over.mk (b i')),
          yoneda.map k.left = d.φ.hom ∧ u ≫ π i' = π i ≫ k ∧ IsModHom H.X u ∧
          (∀ x, r i (O.obj.map d.op x) = k.left.appTop.hom (r i' x)) ∧
          ∀ x, E i (X.val.map d.op x) = u.left.appTop.hom (E i' x) := by
  have := fr.aff
  have := fr.sm
  intro V O hP φ X
  let y := quotientAtlasMap fr.D.X (Over.mk (𝟙 S))
  let z := fr.g.left
  obtain ⟨H,hH,α,hα,ho,hμ⟩ := frameQuotientAutomorphisms fr.D.X
  obtain ⟨cell,hlift⟩ := (isTwoCartesian_swap fr.cart).exists_lift_isEquivalence
  let L := TauCeti.Stack.twoFiberProduct.lift.{1,0} z y p.map (p.map.vcomp M.toBase) cell
  let θ := (TauCeti.Stack.twoFiberProduct.liftCompFst z y p.map (p.map.vcomp M.toBase) cell).symm
  choose b₀ Q R e D j₀ hr hj₀ ha using fun i => frameAtlasTestTorsor fr (v i)
  let b (i : I) := SliceExtension.g ((((v i).vcomp z).app ⟨op (A i)⟩).toFunctor.obj ⟨⟨𝟙 (A i)⟩⟩)
  let W (i : I) := Over.mk ((Q i).π.left ≫ b i)
  let π (i : I) : W i ⟶ Over.mk (b i) := Over.homMk (Q i).π.left rfl
  choose act Y j s hg hc using fun i =>
    frameComparisonChartExists H.X hP hM p.map z y L θ α hα ho hμ hlift (b i)
      (v i) (hv i) (W i) (π i) (D i) (R i) (e i).symm (hr i)
      (fun _ x => frameQuotientProjection fr.D.X ((v i).vcomp z) x)
  have hb (i : I) : (j i).hom ≫ (s i).1.hom = yoneda.map (π i).left := (hg i).1
  obtain ⟨r,E,hsm,hunit,hn,he⟩ := frameChartFunctionEquivalences p.map hM hP A
    (fun i => (W i).left) v hv Y j (fun i => (π i).left) s hb hc
  have hover (i : I) : γ[H.X,W i] ≫ π i = snd H.X (W i) ≫ π i := by
    obtain ⟨_,_,F,_,haction,_⟩ := hg i
    let P := H.X ⊗ W i
    let t := snd H.X (W i) ≫ π i
    let x : {x : P ⟶ W i // x ≫ π i = t} := ⟨snd H.X (W i),rfl⟩
    have h := haction P t x (fst H.X (W i))
    have h' : (fst H.X (W i) • snd H.X (W i)) ≫ π i = t :=
      (congrArg (· ≫ π i) h).trans
        ((F P t).symm (α P (fst H.X (W i)) ≪≫ F P t x)).property
    rw [Hom.smul_def,lift_fst_snd,Category.id_comp] at h'
    exact h'
  refine ⟨H,hH,b,W,π,act,r,E,ha,hover,?_,hsm,hunit,?_⟩
  · intro i σ hσ
    apply frameComparisonTrivialization H.X hP hM p.map z y L θ α (b i)
      (v i) (hv i) (W i) (π i) (Y i) (j i) (s i) (hg i)
    let U := A i
    let x : (schemeStack p.U).toSchPseudofunctor.obj ⟨op U⟩ := ⟨⟨σ⟩⟩
    let l := (L.app ⟨op U⟩).toFunctor.obj x
    let m := l.iso.symm ≪≫ (z.app ⟨op U⟩).toFunctor.mapIso
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op U⟩)).app x).symm ≪≫ hσ)
    have h : l.snd.down.as = b i :=
      (frameQuotientAtlasBase fr.D.X l.snd.down.as).symm.trans
        (HodgeAtoms.Stack.SliceExtension.g_eq_of_hom
          (F := quotientSlice fr.D.X (Over.mk (𝟙 S))) m.hom)
    exact eqToIso (congrArg (fun g => (y.app ⟨op U⟩).toFunctor.obj ⟨⟨g⟩⟩) h.symm) ≪≫ m
  · intro i i' d
    obtain ⟨f,u,k,hf,hsq,hact,hu,hk⟩ := frameComparisonChange H.X hP hM p.map z y L θ α
      (b i) (b i') (v i) (v i') (hv i) (hv i') (W i) (W i') (π i) (π i')
      (Y i) (Y i') (j i) (j i') (s i) (s i') (hg i) (hg i') (by
        intro k g
        have h := HodgeAtoms.Stack.SliceExtension.g_eq_of_hom
          (F := quotientSlice fr.D.X (Over.mk (𝟙 S))) g
        have h' := h.trans (frameQuotientPointBase fr.D.X ((v i').vcomp z) (𝟙 _ ≫ k))
        rw [Category.id_comp] at h'
        exact h'.symm) (hc i' (Y i)) d
    exact ⟨u,k,hk,hsq,hact,hn i i' d k.left hk,he i i' d f u.left hf hu⟩

set_option backward.isDefEq.respectTransparency false in
/-- On every family of étale scheme charts the functions of the frame atlas have compatible affine group actions. Changes of chart are equivariant and each atlas lift gives an equivariant product over its chart. -/
theorem frameAtlasEquivariantFunctions {S : Scheme.{0}} {M : StackOver S}
    (hM : IsDeligneMumford M.X)
    {T : Over S} [GrpObj T] {a : DmStackGroupAction (G := T) M.X M.toBase}
    {p : SmoothAtlas M.X.toSchPseudofunctor}
    (fr : EquivariantFrameClassifyingMap (M := M) a p)
    {I : Type*} (A : I → Scheme.{0})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (A i)) M.X)
    (hv : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i)) :
    letI := fr.aff
    letI := fr.sm
    let V (i : I) : AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj (A i), v i, hv i⟩
    let O := structureSheafCommRing M.X.toSchPseudofunctor
    let hP := schemeStack_isDeligneMumford p.U
    let φ := inducedEtaleRingedToposMorphism p.map hM hP
    let X := (moduleDirectImage φ).obj (SheafOfModules.unit (ringCatSheaf
      (structureSheafCommRing (schemeStack p.U).toSchPseudofunctor)))
    ∃ (H : Grp (Over S)) (_aff : IsAffineHom H.X.hom) (b : ∀ i, A i ⟶ S)
      (W : I → Over S) (π : ∀ i, W i ⟶ Over.mk (b i)) (_act : ∀ i, ModObj H.X (W i))
      (r : ∀ i, O.obj.obj (op (V i)) ≃+* Γ(A i, ⊤))
      (E : ∀ i, X.val.obj (op (V i)) ≃+ Γ((W i).left, ⊤)),
      (∀ i, IsAffineHom (π i).left) ∧
      (∀ i (s : A i ⟶ p.U),
        ((p.map.app ⟨op (A i)⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅
          ((v i).app ⟨op (A i)⟩).toFunctor.obj ⟨⟨𝟙 (A i)⟩⟩) →
        ∃ w : H.X ⊗ Over.mk (b i) ≅ W i, w.hom ≫ π i = snd H.X (Over.mk (b i)) ∧
          @IsModHom _ _ _ _ _ _ H.X _ _ (W i) (TauCeti.freeModObj H.X (Over.mk (b i))) _ w.hom) ∧
      (∀ i (c : (ringCatSheaf O).obj.obj (op (V i))) (x : X.val.obj (op (V i))),
        E i (c • x) = (π i).left.appTop.hom (r i c) * E i x) ∧
      (∀ i x, E i ((moduleDirectImageLaxMonoidalEpsilon φ).val.app (op (V i)) x) =
        (π i).left.appTop.hom (r i x)) ∧
      ∀ i i' (d : V i ⟶ V i'),
        ∃ (u : W i ⟶ W i') (k : Over.mk (b i) ⟶ Over.mk (b i')),
          yoneda.map k.left = d.φ.hom ∧ u ≫ π i' = π i ≫ k ∧ IsModHom H.X u ∧
          (∀ x, r i (O.obj.map d.op x) = k.left.appTop.hom (r i' x)) ∧
          ∀ x, E i (X.val.map d.op x) = u.left.appTop.hom (E i' x) := by
  have := fr.aff
  have := fr.sm
  intro V O hP φ X
  obtain ⟨H,hH,b,W,π,act,r,E,ha,_,ht⟩ := frameAtlasActionsOverBase hM fr A v hv
  exact ⟨H,hH,b,W,π,act,r,E,ha,ht⟩

end HodgeAtoms
