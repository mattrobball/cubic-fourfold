module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.marked.conjugate
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.chain
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
/-- Project the comparison with the marked point and transport its vertical translation to the neutral torsor. -/
theorem fixedLabelConjugate {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (hc : ∀ (U : Over S) (g h : (yonedaGrp.obj G).obj (op U)), g * h = h * g)
    {C D : Type*} [Category* C] [Category* D]
    (I : C ⥤ D) (W : D ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    {J : C ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (e : J ≅ I ⋙ W)
    {x : C} {y : D} (d : I.obj x ≅ y)
    {B : Over S} (k : (trivialTorsorFunctor G).obj B ≅ J.obj x)
    (hk : ∃ h, k.hom.base.left = eqToHom h)
    (he : ∃ h, (e.hom.app x).base.left = eqToHom h)
    (hd : ∃ h, (W.map d.hom).base.left = eqToHom h)
    (s : (W.obj y).base ⟶ (W.obj y).fiber.E) (hs : s ≫ (W.obj y).fiber.π = 𝟙 _)
    (U : Over S) (hy : (W.obj y).base = U) (g : U ⟶ G.X) (t : y ⟶ y)
    (ht : W.map t = verticalBaseAt G (W.obj y).fiber
      (pointedTorsorTranslation G (W.obj y).fiber s hs (eqToHom hy ≫ g⁻¹)))
    (u : x ≅ x) (hu : I.map u.hom ≫ d.hom = d.hom ≫ t) :
    ∃ p : B = U, k.hom ≫ J.map u.inv ≫ k.inv =
      trivialTorsorRightTranslation G (eqToHom p ≫ g) := by
  subst U
  rw [eqToHom_refl, Category.id_comp] at ht
  let a := k ≪≫ e.app x ≪≫ W.mapIso d
  have ha : ∃ h, a.hom.base.left = eqToHom h :=
    eqToHom_comp_of hk (eqToHom_comp_of he hd)
  obtain ⟨p,hp⟩ := trivialTorsorTranslation_conjugated G hc _ s hs g a ha
  refine ⟨p, ?_⟩
  rw [← ht] at hp
  have hw : J.map u.hom ≫ e.hom.app x ≫ W.map d.hom =
      e.hom.app x ≫ W.map d.hom ≫ W.map t := by
    rw [← Category.assoc, e.hom.naturality, Functor.comp_map, Category.assoc,
      ← W.map_comp, hu, W.map_comp]
  have hte : t = d.inv ≫ I.map u.hom ≫ d.hom := by rw [hu, Iso.inv_hom_id_assoc]
  have : IsIso t := hte.symm ▸ (inferInstance : IsIso (d.inv ≫ I.map u.hom ≫ d.hom))
  apply (cancel_mono (a.hom ≫ W.map t)).mp
  rw [hp]
  dsimp only [a, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← hw]
  rw [← Category.assoc (J.map u.inv), ← J.map_comp, Iso.inv_hom_id, J.map_id, Category.id_comp]
end HodgeAtoms.Stack
