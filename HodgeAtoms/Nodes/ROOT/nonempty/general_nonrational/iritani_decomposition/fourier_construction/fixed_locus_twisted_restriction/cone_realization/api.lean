module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_chart_cone.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open TauCeti.Stack
/-- Every vertical arrow at the identity chart is realised by varying the comparison isomorphism in the fibre product. -/
theorem bigJFixed_cone_realization {S U : Scheme.{0}} {B Z : SchPseudofunctor.{0}}
    {X M : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}} (α : X ⟶ M)
    (q : B ⟶ Z) (p : (schemeStack U).toSchPseudofunctor ⟶ Z)
    (j : B ⟶ sliceExtension X) (i : Z ⟶ sliceExtension M)
    [∀ V, (i.app V).toFunctor.Full]
    (e : j ≫ sliceExtensionMap α ≅ q ≫ i) (hZ : IsGroupoidValued Z) :
    let G := map α
    let W := twoFiberProduct q p
    let J := twoFiberProduct.fst q p ≫ j
    let z := twoFiberProduct.snd q p
    let o : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U,⟨⟨𝟙 U⟩⟩⟩
    let t := (map (p ≫ i)).obj o
    let R := map J ⋙ sliceExtensionTotalComparison X
    let g := J ≫ sliceExtensionMap α
    ∀ d : g ≅ z ≫ p ≫ i,
    (∀ V (x : W.obj V), (d.hom.as.app V).toNatTrans.app x =
      (e.hom.as.app V).toNatTrans.app x.fst ≫ (i.app V).toFunctor.map x.iso.hom) →
    ∀ a : ∀ x, G.obj (R.obj x) ⟶ t.fiber.1,
    (∀ x, eqToHom ((map J).obj x).fiber.2.symm ≫ (a x).base.left ≫ eqToHom t.fiber.2 =
        ((map z).obj x).fiber.down.as) →
    (∀ (V : Scheme.{0}) (x y : W.obj ⟨op V⟩)
        (r : (z.app ⟨op V⟩).toFunctor.obj x ⟶ (z.app ⟨op V⟩).toFunctor.obj y)
        (l : (g.app ⟨op V⟩).toFunctor.obj x ⟶ (g.app ⟨op V⟩).toFunctor.obj y),
        l ≫ (d.hom.as.app ⟨op V⟩).toNatTrans.app y =
          (d.hom.as.app ⟨op V⟩).toNatTrans.app x ≫ ((p ≫ i).app ⟨op V⟩).toFunctor.map r →
        ∀ h : G.obj (R.obj ⟨V,x⟩) ⟶ G.obj (R.obj ⟨V,y⟩), HEq h l.1 →
          h ≫ a ⟨V,y⟩ = a ⟨V,x⟩) →
    ∀ (x : B.obj ⟨op U⟩) (l : ((sliceExtensionMap α).app ⟨op U⟩).toFunctor.obj
      ((j.app ⟨op U⟩).toFunctor.obj x) ⟶ t.fiber),
      ∃ f : (q.app ⟨op U⟩).toFunctor.obj x ≅ (p.app ⟨op U⟩).toFunctor.obj o.fiber,
        HEq (a ⟨U,⟨x,o.fiber,f⟩⟩) l.1 := by
  intro G W J z o t R g d hd a ha hv x l
  let b : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op U⟩
  let A := ((sliceExtensionMap α).app b).toFunctor.obj ((j.app b).toFunctor.obj x)
  let F := (i.app b).toFunctor
  let E : A ≅ F.obj ((q.app b).toFunctor.obj x) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)).app x
  have hi := hZ U
  have lift (k : A ⟶ t.fiber) :
      ∃ f : (q.app b).toFunctor.obj x ≅ (p.app b).toFunctor.obj o.fiber,
        E.hom ≫ F.map f.hom = k := by
    let u : (q.app b).toFunctor.obj x ⟶ (p.app b).toFunctor.obj o.fiber := F.preimage (E.inv ≫ k)
    have : IsIso u := IsGroupoid.all_isIso u
    refine ⟨asIso u, ?_⟩
    change E.hom ≫ F.map (F.preimage (E.inv ≫ k)) = k
    rw [F.map_preimage, Iso.hom_inv_id_assoc]
  obtain ⟨f₀,-⟩ := lift l
  let y : W.obj b := ⟨x,o.fiber,f₀⟩
  let c : A ⟶ t.fiber := ⟨a ⟨U,y⟩, IsHomLift.of_fac (totalProj M) (𝟙 U) _
    A.2 t.fiber.2 (ha ⟨U,y⟩).symm⟩
  obtain ⟨f₁,h₁⟩ := lift c
  have : IsIso c := h₁ ▸ (inferInstance : IsIso (E.hom ≫ F.map f₁.hom))
  let m := l ≫ inv c
  obtain ⟨f,hf⟩ := lift (m ≫ E.hom ≫ F.map f₀.hom)
  let w : W.obj b := ⟨x,o.fiber,f⟩
  have he : (e.hom.as.app b).toNatTrans.app x = E.hom := by
    change _ = (Pseudofunctor.StrongTrans.isoApp e b).hom.toNatTrans.app x
    rw [Pseudofunctor.StrongTrans.isoApp_hom]
  have eq := hv U w y (𝟙 _) m (by
    rw [hd,hd]
    erw [CategoryTheory.Functor.map_id,Category.comp_id]
    change m ≫ (e.hom.as.app b).toNatTrans.app x ≫ F.map f₀.hom =
      (e.hom.as.app b).toNatTrans.app x ≫ F.map f.hom
    rw [he,hf]) m.1 HEq.rfl
  refine ⟨f,heq_of_eq ?_⟩
  exact eq.symm.trans (congrArg Subtype.val (show m ≫ c = l by simp [m]))
end HodgeAtoms
