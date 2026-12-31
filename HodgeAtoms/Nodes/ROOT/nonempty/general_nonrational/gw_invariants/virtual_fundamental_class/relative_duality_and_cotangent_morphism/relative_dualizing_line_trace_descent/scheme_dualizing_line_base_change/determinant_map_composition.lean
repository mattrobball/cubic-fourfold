module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Coherence
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence

public section

open CategoryTheory AlgebraicGeometry Scheme.Modules
open scoped MonoidalCategory

namespace HodgeAtoms

local notation "pasteMap[" f ", " g ", " M ", " a ", " b "]" =>
  NatTrans.app (Iso.inv (pullbackComp f g)) M ≫ CategoryTheory.Functor.map (pullback f) a ≫ b

local notation "extMap[" f ", " W ", " n ", " m ", " E ", " D ", " t ", " h "]" =>
  NatTrans.app (pullbackExteriorPowerComparison f n) E ≫
    CategoryTheory.Functor.map (SheafOfModules.exteriorPower (Scheme.sheaf W) n) t ≫
    eqToHom (congrArg (fun j => CategoryTheory.Functor.obj (SheafOfModules.exteriorPower (Scheme.sheaf W) j) D)
      (show n = m from h))

set_option backward.isDefEq.respectTransparency.types false in
/-- Exterior powers of comparison maps compose, including transport in the degree. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.paste_normalized.0.HodgeAtoms.paste_exterior_maps"]
lemma paste_exterior_maps {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {A : Z.Modules} {B : Y.Modules} {C : X.Modules}
    (a : (pullback g).obj A ⟶ B) (b : (pullback f).obj B ⟶ C)
    {n m p : ℕ} (e : n = m) (e' : m = p) :
    pasteMap[f, g, (SheafOfModules.exteriorPower Z.sheaf n).obj A,
      (extMap[g, Y, n, m, A, B, a, e]), (extMap[f, X, m, p, B, C, b, e'])] =
    extMap[(f ≫ g), X, n, p, A, C, (pasteMap[f, g, A, a, b]), (e.trans e')] := by
  subst m p
  have hn : (pullback f).map ((SheafOfModules.exteriorPower Y.sheaf n).map a) ≫
      (pullbackExteriorPowerComparison f n).app B =
      (pullbackExteriorPowerComparison f n).app ((pullback g).obj A) ≫
        (SheafOfModules.exteriorPower X.sheaf n).map ((pullback f).map a) :=
    (pullbackExteriorPowerComparison f n).naturality a
  simp only [eqToHom_refl, Category.comp_id, Functor.map_comp, Category.assoc]
  erw [reassoc_of% hn,
    reassoc_of% TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp f g n A]
  rfl

local notation "dualMap[" f ", " X ", " Y ", " N ", " a "]" =>
  NatTrans.app (CategoryTheory.Functor.ihomComparison (pullback f) N) (𝟙_ (Scheme.Modules Y)) ≫
    CategoryTheory.Functor.map (ihom (CategoryTheory.Functor.obj (pullback f) N)) (Iso.hom (pullbackObjUnitIso f)) ≫
      NatTrans.app (MonoidalClosed.pre a) (𝟙_ (Scheme.Modules X))

set_option backward.isDefEq.respectTransparency.types false in
/-- Dualize the inverse comparison on the second determinant factor. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.paste_normalized.0.HodgeAtoms.paste_dual_maps"]
lemma paste_dual_maps {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {A : Z.Modules} {B : Y.Modules} {C : X.Modules}
    (a : (pullback g).obj A ≅ B) (b : (pullback f).obj B ≅ C)
    (c : (pullback (f ≫ g)).obj A ≅ C)
    (hc : pasteMap[f, g, A, a.hom, b.hom] = c.hom) :
    pasteMap[f, g, (ihom A).obj (𝟙_ Z.Modules),
      (dualMap[g, Y, Z, A, a.inv]), (dualMap[f, X, Y, B, b.inv])] =
      dualMap[(f ≫ g), X, Z, A, c.inv] := by
  have h : c = ((pullbackComp f g).app A).symm ≪≫ (pullback f).mapIso a ≪≫ b :=
    Iso.ext hc.symm
  subst c
  have hu := Scheme.Hom.pullback_ihomComparison_app_unit_comp f g A
  rw [Functor.map_comp, Category.assoc] at hu
  simp only [Iso.trans_inv, Iso.symm_inv, Iso.app_hom, Functor.mapIso_inv,
    MonoidalClosed.pre_map, NatTrans.comp_app, Functor.map_comp, Category.assoc]
  erw [Functor.map_pre_app_comp_ihomComparison_app_assoc (pullback f) a.inv,
    reassoc_of% MonoidalClosed.pre_comm_ihom_map ((pullback f).map a.inv)
      (pullbackObjUnitIso f).hom, reassoc_of% hu]

set_option backward.isDefEq.respectTransparency.types false in
/-- Tensoring two pairs of successive comparison maps commutes with pasting. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.paste_normalized.0.HodgeAtoms.paste_tensor_maps"]
lemma paste_tensor_maps {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {A D : Z.Modules} {B E : Y.Modules} {C F : X.Modules}
    (a : (pullback g).obj A ⟶ B) (d : (pullback g).obj D ⟶ E)
    (b : (pullback f).obj B ⟶ C) (e : (pullback f).obj E ⟶ F)
    (s : (pullback (f ≫ g)).obj A ⟶ C) (t : (pullback (f ≫ g)).obj D ⟶ F)
    (hs : pasteMap[f, g, A, a, b] = s) (ht : pasteMap[f, g, D, d, e] = t) :
    pasteMap[f, g, (A ⊗ D),
      (Functor.OplaxMonoidal.δ (pullback g) A D ≫ (a ⊗ₘ d)),
      (Functor.OplaxMonoidal.δ (pullback f) B E ≫ (b ⊗ₘ e))] =
      Functor.OplaxMonoidal.δ (pullback (f ≫ g)) A D ≫ (s ⊗ₘ t) := by
  subst s t
  rw [pullback_comp_δ f g A D, (pullback f).map_comp
    (Functor.OplaxMonoidal.δ (pullback g) A D) (a ⊗ₘ d)]
  simp only [Category.assoc]
  rw [← Functor.OplaxMonoidal.δ_natural_assoc (pullback f) a d (b ⊗ₘ e),
    MonoidalCategory.tensorHom_comp_tensorHom ((pullback f).map a) ((pullback f).map d) b e,
    MonoidalCategory.tensorHom_comp_tensorHom ((pullbackComp f g).hom.app A)
      ((pullbackComp f g).hom.app D),
    Iso.hom_inv_id_app_assoc (pullbackComp f g) A,
    Iso.hom_inv_id_app_assoc (pullbackComp f g) D]

end HodgeAtoms
