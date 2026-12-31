module
import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_unit_square.api
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.quotient_frame
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.chart_equivalence
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.slice_classifier
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.section_square
import HodgeAtoms.Nodes.def.stack_layer.total_square_transport
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{u}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1})

/-- When sections of a torsor functor are represented by arrows to a universal object, its classifying map admits a Cartesian square with the standard classifying atlas and the scheme underlying the universal object. The map retains its total-category comparison. -/
theorem frameSquareOfSections
    (G : Grp (Over S)) [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hs : F.IsStack (Scheme.fppfTopology.over S))
    (L : F.CoGrothendieck ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (h : ∀ x, (L.obj x).base = x.base)
    (hm : ∀ {x y : F.CoGrothendieck} (f : x ⟶ y),
      (L.map f).base ≫ eqToHom (h y) = eqToHom (h x) ≫ f.base)
    (a : F.CoGrothendieck)
    (s : ∀ x : F.CoGrothendieck, (x ⟶ a) → (x.base ⟶ ((torsorTotalSpace G).obj (L.obj x)).X))
    (sp : ∀ x v, s x v ≫ (L.obj x).fiber.π = eqToHom (h x).symm)
    (su : ∀ x l, l ≫ (L.obj x).fiber.π = eqToHom (h x).symm → ∃! v, s x v = l)
    (sn : ∀ {x y : F.CoGrothendieck} (f : x ⟶ y) v,
      s x (f ≫ v) ≫ ((torsorTotalSpace G).map (L.map f)).hom = f.base ≫ s y v) :
    let M := StackOver.ofSlice F hG hs
    let B := quotientStackOver G.X (Over.mk (𝟙 S))
    ∃ (g : StackOver.Hom M B)
      (e : Pseudofunctor.CoGrothendieck.map g.left ⋙
        sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S))) ≅
        sliceExtensionTotalComparison F ⋙ L),
      (∀ x, ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map (e.hom.app x) = eqToHom h) ∧
      ∃ p : StackInGroupoids.Hom (schemeStack a.base.left) M.X,
        IsTwoCartesian (A := schemeStack a.base.left) (B := schemeStack S) (C := M.X) (D := B.X)
          (p.vcomp M.toBase) p (quotientAtlasMap G.X (Over.mk (𝟙 S))) g.left := by
  intro M B
  obtain ⟨g,e,he⟩ := frameSliceClassifier F G hG hs L h hm
  obtain ⟨c,hc,hc'⟩ := frameChartEquivalence F hG a
  obtain ⟨ε,hε,full,ess⟩ := frameSectionSquare F G L h hm a s sp su sn
  let K := Over.forget a
  let p := K ⋙ Pseudofunctor.CoGrothendieck.forget F
  have hl : L ⋙ Pseudofunctor.CoGrothendieck.forget _ = Pseudofunctor.CoGrothendieck.forget F :=
    CategoryTheory.Functor.ext h (fun x y f => by
      change (L.map f).base = eqToHom (h x) ≫ f.base ≫ eqToHom (h y).symm
      rw [← Category.assoc, ← hm, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
  obtain ⟨q,ep,hep⟩ := exists_strongTrans_of_model
    (F := (schemeStack a.base.left).toSchPseudofunctor) (H := (schemeStack S).toSchPseudofunctor)
    (fun T => (schemeStack S).isGroupoid _) (Over.forget S) (schemeStackTotalFunctor S)
    schemeStackTotalFunctor_forget (c ⋙ p) hc'
  have := sliceExtensionTotalComparison_isEquivalence F
  have := sliceExtensionTotalComparison_isEquivalence (quotientSlice G.X (Over.mk (𝟙 S)))
  obtain ⟨k,t,_,et,sq,_,het,_⟩ := exists_twoCartesianSquareAt_of_models_iso
    (P := sliceExtension F) (H := sliceExtension (quotientSlice G.X (Over.mk (𝟙 S))))
    (Y := (schemeStack S).toSchPseudofunctor) (F := (schemeStack a.base.left).toSchPseudofunctor)
    (fun T => M.X.isGroupoid _) (fun T => B.X.isGroupoid _) (fun T => (schemeStack S).isGroupoid _)
    g.left q (K ⋙ totalProj F) (totalProj F) (totalProj (quotientSlice G.X (Over.mk (𝟙 S))))
    (Over.forget S) (K' := K) (Q' := L) (p' := p) (t' := trivialTorsorFunctor G)
    rfl (congrArg (· ⋙ Over.forget S) hl) (congrArg (· ⋙ Over.forget S) (trivialTorsorFunctor_forget G))
    c (sliceExtensionTotalComparison F)
    (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))) (schemeStackTotalFunctor S)
    hc' (totalComparison_forget _) (totalComparison_forget _) schemeStackTotalFunctor_forget
    e he ep hep ε hε full ess
  have cart : IsTwoCartesian (A := schemeStack a.base.left) (B := M.X) (C := schemeStack S)
      (D := B.X) k q g.left t := ⟨sq.square,sq.apex_eq,sq.fst_heq,sq.snd_heq⟩
  obtain ⟨i⟩ := quotientUnitAtlasComparison G t (fun T x => by
    let w : (schemeStack S).toSchPseudofunctor.CoGrothendieck := ⟨T, ⟨⟨x⟩⟩⟩
    have hw : (schemeStackTotalFunctor S).obj w = Over.mk x := schemeStackTotalFunctor_obj S w
    rw [← hw]
    exact ⟨et.app w, het w⟩)
  exact ⟨g,e,he,k,frameSquareOverBase G g k q
    (isTwoCartesian_swap (isTwoCartesian_of_iso_bottom i.symm cart))⟩

end HodgeAtoms
