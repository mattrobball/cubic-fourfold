module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_class_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.closed_substack_class.flat_cover

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- Let the total category of a stack map fully and essentially surjectively to the big flat site of a stack over a
base, over the underlying schemes, and let `T` be a condition on sections of a presheaf stable under restriction. A
section is flat locally on schemes a restriction of sections satisfying `T` exactly when it satisfies `T` after
restriction to a covering of the site. -/
theorem local_on_points_iff {S : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)] (site : StackBigFlatSite S F)
    {G : Pseudofunctor (LocallyDiscrete Scheme.{0}ᵒᵖ) Cat.{0, 1}}
    (pt : G.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck) [pt.EssSurj] [pt.Full]
    (Θ : pt ⋙ AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S ≅
      Pseudofunctor.CoGrothendieck.forget G)
    (H : (AsSmall.{1} F.CoGrothendieck)ᵒᵖ ⥤ AddCommGrpCat.{1})
    (R : ∀ x : G.CoGrothendieck, H.obj (op (pt.obj x)) → Prop)
    (T : ∀ W : AsSmall.{1} F.CoGrothendieck, H.obj (op W) → Prop)
    (hT : ∀ (W' W : AsSmall.{1} F.CoGrothendieck) (g : W' ⟶ W) (m : H.obj (op W)), T W m → T W' (H.map g.op m))
    (hR : ∀ x m, R x m ↔ T (pt.obj x) m) (x : G.CoGrothendieck) (m : H.obj (op (pt.obj x))) :
    (∃ U : Sieve x.base, U ∈ Scheme.fppfTopology x.base ∧
      ∀ (y : G.CoGrothendieck) (f : y ⟶ x), U f.base →
        ∃ (z : G.CoGrothendieck) (g : y ⟶ z) (n : H.obj (op (pt.obj z))),
          R z n ∧ H.map (pt.map g).op n = H.map (pt.map f).op m) ↔
      ∃ U ∈ (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology (pt.obj x),
        ∀ ⦃W : AsSmall.{1} F.CoGrothendieck⦄ (g : W ⟶ pt.obj x), U g → T W (H.map g.op m) := by
  let Φ := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S
  have comp : ∀ {a b c : (AsSmall.{1} F.CoGrothendieck)} (α : a ⟶ b) (β : b ⟶ c) (s : H.obj (op c)),
      H.map (α ≫ β).op s = H.map α.op (H.map β.op s) := fun α β s =>
    ConcreteCategory.congr_hom (H.map_comp β.op α.op) s
  have one : ∀ {a : (AsSmall.{1} F.CoGrothendieck)} (s : H.obj (op a)), H.map (𝟙 a).op s = s := fun s =>
    ConcreteCategory.congr_hom (H.map_id _) s
  have nat : ∀ {y : G.CoGrothendieck} (f : y ⟶ x), Φ.map (pt.map f) ≫ Θ.hom.app x = Θ.hom.app y ≫ f.base :=
    fun f => Θ.hom.naturality f
  have sq₁ : ∀ {a b c d e : Scheme.{0}} (i : a ≅ b) (j : c ≅ d) (u : a ⟶ c) (v : b ⟶ d) (p : a ⟶ e) (q : e ⟶ c),
      u ≫ j.hom = i.hom ≫ v → u = p ≫ q → v = (i.inv ≫ p) ≫ q ≫ j.hom := by
    intro a b c d e i j u v p q h h'
    rw [← cancel_epi i.hom, ← h, h']
    simp
  have sq₂ : ∀ {a b c d : Scheme.{0}} (i : a ≅ b) (j : c ≅ d) (u : a ⟶ c) (v : b ⟶ d),
      u ≫ j.hom = i.hom ≫ v → u = i.hom ≫ v ≫ j.inv := by
    intro a b c d i j u v h
    rw [← cancel_mono j.hom, h]
    simp
  constructor
  · rintro ⟨U, hU, h⟩
    refine ⟨(U.pullback (Θ.app x).hom).functorPullback Φ,
      bigFlat_functorPullback_mem site _ _ (Scheme.fppfTopology.pullback_stable _ hU), fun W g hg => ?_⟩
    let y := pt.objPreimage W
    let i : pt.obj y ≅ W := pt.objObjPreimageIso W
    let f : y ⟶ x := pt.preimage (i.hom ≫ g)
    have hf : pt.map f = i.hom ≫ g := pt.map_preimage _
    have e : f.base = ((Θ.app y).inv ≫ Φ.map i.hom) ≫ Φ.map g ≫ (Θ.app x).hom :=
      sq₁ (Θ.app y) (Θ.app x) _ _ _ _ (nat f) ((congrArg Φ.map hf).trans (Φ.map_comp _ _))
    have hb : U.arrows f.base := (congrArg (fun q => U.arrows q) e).mpr (U.downward_closed hg _)
    obtain ⟨z, k, n, hn, e⟩ := h y f hb
    have t := hT _ _ i.inv _ (hT _ _ (pt.map k) n ((hR z n).mp hn))
    rw [e, hf, ← comp, Iso.inv_hom_id_assoc] at t
    exact t
  · rintro ⟨U, hU, h⟩
    obtain ⟨R', hR', H'⟩ := flatSite_exists_fppf_sieve F site _ U hU
    refine ⟨R'.pullback (Θ.app x).inv, Scheme.fppfTopology.pullback_stable _ hR', fun y f hf => ?_⟩
    refine ⟨y, 𝟙 y, H.map (pt.map f).op m, (hR y _).mpr (h _ (H' _ ?_)), ?_⟩
    · exact (congrArg (fun q => R'.arrows q) (sq₂ (Θ.app y) (Θ.app x) _ _ (nat f))).mpr
        (R'.downward_closed hf (Θ.app y).hom)
    · rw [pt.map_id]
      exact one _

end HodgeAtoms.Stack
