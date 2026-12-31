module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.signed_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pullback_cochain_dual
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale
public section
set_option autoImplicit false
set_option synthInstance.maxSize 512
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

/-- A cochain comparison in the presence of identifications in degree one
takes compatible signed cycles to one another. -/
theorem markedDualReindexComponent {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {M Z : C} {N W : D}
    {X Y : CochainComplex C ℤ} {X' Y' Z' : CochainComplex D ℤ}
    (x : M ⟶ X.X 1) (a : X ≅ Y) (b : Y.X 1 ⟶ Z) (j : M ⟶ Z)
    (z : N ⟶ X'.X 1) (u : X' ≅ Y') (v : Y' ≅ Z') (c : Z'.X 1 ≅ W) (k : N ⟶ W)
    (w : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X ⟶ X')
    (p : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y ⟶ Z')
    (l : F.obj Z ⟶ W) (m : F.obj M ⟶ N)
    (h₁ : x ≫ a.hom.f 1 ≫ b = -j) (h₂ : z ≫ u.hom.f 1 ≫ v.hom.f 1 ≫ c.hom = -k)
    (hw : (F.mapHomologicalComplex (ComplexShape.up ℤ)).map a.hom ≫ p = w ≫ u.hom ≫ v.hom)
    (hp : p.f 1 ≫ c.hom = F.map b ≫ l)
    (hm : m ≫ k = F.map j ≫ l) :
    F.map x ≫ w.f 1 = m ≫ z := by
  let ev := HomologicalComplex.eval D (ComplexShape.up ℤ) 1
  exact markedDualReindexCancel F x (a.hom.f 1) b j z (ev.mapIso u).hom (ev.mapIso v).hom
    c.hom k (w.f 1) (p.f 1) l m h₁ h₂ (congrArg ev.map hw) hp hm

end HodgeAtoms.Stack
