module
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.pointed_torsor_translation.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.labelled_cell_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.character_line_trivial_action
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor.hom_of_section.api
public section
open CategoryTheory Opposite AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
/-- For a commutative group every trivialization identifies pointed translation with right translation. -/
theorem trivialTorsorRightTranslation_vertical {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (hc : ∀ (U : Over S) (g h : (yonedaGrp.obj G).obj (op U)), g * h = h * g)
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) (g : U ⟶ G.X)
    (e : (trivialTorsorFunctor G).obj U ⟶
      (⟨U,q⟩ : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck))
    (he : ∃ h, e.base = eqToHom h) :
    trivialTorsorRightTranslation G g ≫ e =
      e ≫ verticalBaseAt G q (pointedTorsorTranslation G q s hs g) := by
  let y : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck := ⟨U,q⟩
  let R := torsorTotalSpace G
  let b : ((trivialTorsorFunctor G).obj U).base = U := Functor.congr_obj (trivialTorsorFunctor_forget G) U
  have hb : e.base = eqToHom b := he.choose_spec
  let a := (trivialTorsorPointedFamily G).sec U
  let t : U ⟶ q.E := eqToHom b.symm ≫ a ≫ (R.map e).hom
  have ht : t ≫ q.π = 𝟙 U := by
    dsimp only [t,a,R]
    rw [Category.assoc, Category.assoc, torsorTotalSpace_map_π e, hb,
      ← Category.assoc ((trivialTorsorPointedFamily G).sec U), (trivialTorsorPointedFamily G).sec_π]
    simp
  rw [pointedTorsorTranslation_indep_section G hc q s t hs ht g]
  let := q.act
  let := ((trivialTorsorFunctor G).obj U).fiber.act
  let hm : IsModHom G.X (R.map e).hom := (R.map e).isModHom
  apply (trivialTorsorFunctor_existsUnique_hom G y (𝟙 U) (sectionTranslate G q g t)
    (sectionTranslate_over G q g t ht) b).unique
  · refine ⟨?_, ?_⟩
    · change (trivialTorsorRightTranslation G g).base ≫ e.base = _
      rw [trivialTorsorRightTranslation_base, hb, Category.id_comp, Category.comp_id]
    rw [Functor.map_comp, Mod.comp_hom', ← Category.assoc, trivialTorsorRightTranslation_sec, sectionTranslate_eq]
    change (lift (eqToHom b ≫ g) a ≫ γ[G.X, _]) ≫ (R.map e).hom = eqToHom b ≫ lift g t ≫ γ[G.X, q.E]
    have hmod : γ[G.X, ((trivialTorsorFunctor G).obj U).fiber.E] ≫ (R.map e).hom =
        (G.X ◁ (R.map e).hom) ≫ γ[G.X, q.E] := hm.smul_hom
    rw [Category.assoc, hmod, lift_whiskerLeft_assoc, ← Category.assoc (eqToHom b),
      comp_lift, show eqToHom b ≫ t = a ≫ (R.map e).hom by simp [t]]
  · refine ⟨?_, ?_⟩
    · change e.base ≫ 𝟙 U = _
      rw [hb]
    rw [Functor.map_comp, Mod.comp_hom', torsorTotalSpace_verticalBaseAt]
    change a ≫ (R.map e).hom ≫ (pointedTorsorTranslation G q t ht g).u = _
    rw [← pointedTorsorTranslation_section G q t ht g]
    simp [t]
end HodgeAtoms.Stack
