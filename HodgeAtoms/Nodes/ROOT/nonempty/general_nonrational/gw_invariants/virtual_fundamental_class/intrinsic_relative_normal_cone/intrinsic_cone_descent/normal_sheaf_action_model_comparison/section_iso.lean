module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.section_lemmas

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.section_objects
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.native_scaled
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.scalar_section_restriction_comparison_public.scalarSectionRestrictionIso
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Snd(" B ", " b ", " π ")" =>
  TauCeti.Stack.twoFiberProduct.snd.{1,0} (TauCeti.Stack.twoFiberProduct.snd.{1,0}
    (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} B ↘ B)) b) π
set_option quotPrecheck false in
local notation "CG(" a ")" => Pseudofunctor.CoGrothendieck.map a
set_option quotPrecheck false in
set_option hygiene false in
local notation "pt(" z ", " s ")" =>
  (⟨(z).base, (scalarSectionOnTest π p (z).base s).obj (z).fiber⟩ :
    (actionDomain X N π p).CoGrothendieck)
set_option quotPrecheck false in
local notation "R(" B ")" => (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf B)).obj
open Pseudofunctor.CoGrothendieck (map forget)
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The chosen comparison of scalar multiples on each test lifts to an action
isomorphism whose flattened section components are the given comparisons. -/
theorem normalActionSectionIso {Base : Scheme.{0}}
    {X N : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X (schemeStack Base)}
    {π : StackInGroupoids.Hom N X}
    (act : HodgeAtoms.Cones.PointedContractingA1Action X N π p)
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck)
    (D : (actionDomain X N π p).CoGrothendieck ⥤
      (TauCeti.Stack.twoFiberProduct.{2,1,0,1}
        (scalarProdSnd (R(Base)) Fbig) (totalStackProj P)).CoGrothendieck)
    (hd : D ⋙ map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
      (scalarProdSnd (R(Base)) Fbig) (totalStackProj P)) = CG(Snd(Base,p,π)) ⋙ m.functor)
    (hc : ∀ a, HEq (D.obj a).fiber.fst.1.as.down
      (a.fiber.fst.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit))) :
      let n := m.functor ⋙ totalStackComparison P
      ∀ (s : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
          (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj.obj
            (op (n.obj z).base.base))
        (c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
          let y := n.obj z
          n.obj ⟨z.base, (act.m z.base r).obj z.fiber⟩ ≅
            ⟨y.base, (L.scalar y.base (s z r)).obj y.fiber⟩)
        (z0 : ∀ z : N.toSchPseudofunctor.CoGrothendieck,
          let y := n.obj z
          n.obj ⟨z.base, (act.zeroSection.app ⟨op z.base⟩).toFunctor.obj
            ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅
            ⟨y.base, @MonoidalCategoryStruct.tensorUnit (P.obj ⟨op y.base⟩) _
              (L.monoidal y.base).toMonoidalCategoryStruct⟩),
        (∀ z r, HEq (s z r).down r) →
        normalGlobalScalarCoherence act L n s c z0 →
        ∃ j : map act.action ⋙ m.functor ≅ D ⋙ map (nativeScalarAction L),
          ∀ z r, HEq ((totalStackComparison P).map (j.hom.app pt(z,r))) (c z r).hom := by
  intro n s c z0 hs h
  let T := totalStackComparison P
  let Q := CG(Snd(Base,p,π))
  let V := map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
    (scalarProdSnd (R(Base)) Fbig) (totalStackProj P))
  let A := map act.action ⋙ m.functor
  let B := D ⋙ map (nativeScalarAction L)
  have H : (D ⋙ V) ⋙ T = Q ⋙ n := congrArg (fun W => W ⋙ T) hd
  have data (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)) :
      HEq (D.obj pt(z,r)).fiber.fst.1.as (s z r) ∧
      (B ⋙ T).obj pt(z,r) = ⟨(n.obj z).base, (L.scalar (n.obj z).base (s z r)).obj (n.obj z).fiber⟩ := by
    refine normalNativeScaledObject L _ _ _ (Functor.congr_obj H pt(z,r)) ?_
    have he : (pt(z,r)).fiber.fst.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit) = r :=
      AffineSpace.homOfVector_appTop_coord _ _ _
    exact (hc pt(z,r)).trans ((heq_of_eq he).trans (hs z r).symm)
  let i (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)) :
      (A ⋙ T).obj pt(z,r) ≅ (B ⋙ T).obj pt(z,r) :=
    c z r ≪≫ eqToIso (data z r).2.symm
  have hi : ∀ (z w : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤))
      (t : Γ(w.base, ⊤)) (k : pt(z,r) ⟶ pt(w,t)),
      (A ⋙ T).map k ≫ (i w t).hom = (i z r).hom ≫ (B ⋙ T).map k := by
    intro z w r t k
    obtain ⟨f,hf⟩ : ∃ f : z ⟶ w, Q.map k = f := ⟨_, rfl⟩
    obtain ⟨hr,hk⟩ := normalSectionActionMap π p act z w r t k
    change r = (Q.map k).base.appTop t at hr
    rw [hf] at hr
    change r = f.base.appTop t at hr
    subst r
    have hg : (map act.action).map k = normalActionScaledArrow act f t := by
      have a : ∀ g : z ⟶ w, g = f → HEq (normalActionScaledArrow act g t) (normalActionScaledArrow act f t) := by
        rintro _ rfl
        rfl
      exact eq_of_heq (hk.trans (a _ hf))
    obtain ⟨hres,hnat⟩ := ((normalGlobalScalarCoherence_iff act L n s c z0).mp h).2 f t
    obtain ⟨hn,hnative⟩ := normalNativeScaledMap L (D.map k)
    have hmap : HEq (((D ⋙ V) ⋙ T).map k) (n.map f) := by
      rw [H]
      exact heq_of_eq (congrArg n.map hf)
    have ht := normalPicardScaledTransport L (f := ((D ⋙ V) ⋙ T).map k) (g := n.map f)
      (r := (D.obj pt(z,f.base.appTop t)).fiber.fst.1.as) (s := (D.obj pt(w,t)).fiber.fst.1.as)
      (r' := s z (f.base.appTop t)) (s' := s w t)
      hn hres (Functor.congr_obj H pt(z,f.base.appTop t)) (Functor.congr_obj H pt(w,t)) hmap
      (data z (f.base.appTop t)).1 (data w t).1 (data z (f.base.appTop t)).2 (data w t).2
    apply (cancel_mono (eqToHom (data w t).2)).mp
    change (n.map ((map act.action).map k) ≫ (c w t).hom ≫ eqToHom (data w t).2.symm) ≫ _ =
      (((c z (f.base.appTop t)).hom ≫ eqToHom (data z (f.base.appTop t)).2.symm) ≫
         T.map ((map (nativeScalarAction L)).map (D.map k))) ≫ _
    rw [hg, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      hnat, Category.assoc, hnative]
    erw [ht, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  obtain ⟨j,hj⟩ := normalSectionNatIso π p _ _ i hi
  let _ : T.IsEquivalence := totalStackComparison_isEquivalence P
  let u : A ≅ B := NatIso.ofComponents (fun x => T.preimageIso (j.app x)) (by
    intro x y f
    apply T.map_injective
    rw [T.map_comp, T.map_comp, Functor.preimageIso_hom, Functor.preimageIso_hom,
      T.map_preimage, T.map_preimage]
    exact j.hom.naturality f)
  refine ⟨u, fun z r => ?_⟩
  change HEq (T.map (T.preimage (j.hom.app pt(z,r)))) _
  rw [T.map_preimage, hj]
  have aux {x y y' : P.CoGrothendieck} (g : x ⟶ y) (e : y = y') :
      HEq (g ≫ eqToHom e) g := by subst y'; simp
  exact aux (c z r).hom (data z r).2.symm

end HodgeAtoms.Stack
