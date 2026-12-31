module
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.label_coordinate.api
import all HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_total_public.schemeActionLabelsMap
import all HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_total_public.schemeActionPointsMap
public section
open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- A map carrying one marked unit to another with label g is the
corresponding right translation after transport of the base. -/
theorem rightTranslationOfLabel {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {U V : Over S} {x y : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (ex : x = (trivialTorsorFunctor G).obj U) (ey : y = (trivialTorsorFunctor G).obj V)
    (f : x ⟶ y) (g : V ⟶ G.X) :
    let s := trivialTorsorPointedFamily G
    let k := unitLabel (s.sec V ≫ ((torsorTotalSpace G).map (eqToHom ey.symm)).hom)
    let k' := unitLabel (s.sec U ≫ ((torsorTotalSpace G).map (eqToHom ex.symm)).hom)
    let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op V)
    ∀ (m : k ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map f)).obj k') h h',
      m.base = eqToHom h ≫ (⟨𝟙 (op V), g⟩ : b ⟶ b) ≫ eqToHom h' →
      ∃ e : U = V, f ≫ eqToHom ey =
        eqToHom ex ≫ (trivialTorsorFunctor G).map (eqToHom e) ≫ trivialTorsorRightTranslation G g := by
  subst x y
  intro s k k' b m h h' hm
  have hu : ((trivialTorsorFunctor G).obj U).base = U := Functor.congr_obj (trivialTorsorFunctor_forget G) U
  have he : V = ((trivialTorsorFunctor G).obj U).base :=
    congrArg (fun z => z.base.unop) h'
  have eu := he.trans hu
  subst U
  refine ⟨rfl, ?_⟩
  simp only [eqToHom_refl, (trivialTorsorFunctor G).map_id V, Category.id_comp, Category.comp_id]
  apply trivialTorsorSection_ext
  have ht := unitLabelArrow_section G hu g
    (s.sec V ≫ ((torsorTotalSpace G).map (𝟙 _)).hom)
    ((s.sec V ≫ ((torsorTotalSpace G).map (𝟙 _)).hom) ≫ ((torsorTotalSpace G).map f).hom)
    m h h' hm
  simp only [(torsorTotalSpace G).map_id ((trivialTorsorFunctor G).obj V), Mod.id_hom, Category.comp_id] at ht
  exact ht.trans (trivialTorsorRightTranslation_sec G g).symm

end HodgeAtoms
