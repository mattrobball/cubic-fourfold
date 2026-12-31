module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.orderedDeterminantBaseChange.conormalSection_cube.transport.api
import Mathlib.Tactic.CategoryTheory.Slice

public section

open CategoryTheory AlgebraicGeometry Opposite
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso
  pullbackExteriorPowerComparison)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- Consider a commutative cube of schemes with opposite faces given by chart squares for closed immersions i and i′. Suppose a comparison of their pulled back ideals induces the given conormal isomorphism via the canonical pullback descriptions. For two ideal sections corresponding on the ambient charts, their restrictions to the closed charts correspond under the conormal isomorphism and the composition isomorphisms. -/
theorem conormalSection_cube
    {C P C' P' X X' Y Y' : Scheme.{u}}
    (i : C ⟶ P) [IsClosedImmersion i] (i' : C' ⟶ P') [IsClosedImmersion i']
    (h : P' ⟶ P) (g' : C' ⟶ C) (wi : g' ≫ i = i' ≫ h)
    (a : X ⟶ P) (a' : X' ⟶ P') (j : X' ⟶ X) (wa : a' ≫ h = j ≫ a)
    (q : Y ⟶ X) (q' : Y' ⟶ X') (g : Y' ⟶ Y) (wq : g ≫ q = q' ≫ j)
    (k : Y ⟶ C) (k' : Y' ⟶ C') (ek : k' ≫ g' = g ≫ k)
    (w : k ≫ i = q ≫ a) (w' : k' ≫ i' = q' ≫ a')
    (N : (pullback g').obj i.conormal.obj ≅ i'.conormal.obj)
    (f : (pullback h).obj i.ker.sheaf ⟶ i'.ker.sheaf)
    (hf : (pullback g').map i.conormalObjIsoPullbackKer.hom ≫
        (pullbackComp g' i).hom.app _ ≫ (pullbackCongr wi).hom.app _ ≫
        (pullbackComp i' h).inv.app _ ≫ (pullback i').map f =
      N.hom ≫ i'.conormalObjIsoPullbackKer.hom)
    (x : 𝟙_ X.Modules ⟶ (pullback a).obj i.ker.sheaf)
    (x' : 𝟙_ X'.Modules ⟶ (pullback a').obj i'.ker.sheaf)
    (hx : x' = ((pullbackObjUnitIso j).inv ≫ (pullback j).map x ≫
        (pullbackComp j a).hom.app _) ≫ (pullbackCongr wa.symm).hom.app _ ≫
          (pullbackComp a' h).inv.app _ ≫ (pullback a').map f) :
    let v := (pullbackComp q a).app i.ker.sheaf ≪≫ (pullbackCongr w.symm).app _ ≪≫
      ((pullbackComp k i).app _).symm ≪≫ (pullback k).mapIso i.conormalObjIsoPullbackKer.symm
    let v' := (pullbackComp q' a').app i'.ker.sheaf ≪≫ (pullbackCongr w'.symm).app _ ≪≫
      ((pullbackComp k' i').app _).symm ≪≫ (pullback k').mapIso i'.conormalObjIsoPullbackKer.symm
    (pullbackObjUnitIso q').inv ≫ (pullback q').map x' ≫ v'.hom =
      (pullbackObjUnitIso g).inv ≫
        (pullback g).map ((pullbackObjUnitIso q).inv ≫ (pullback q).map x ≫ v.hom) ≫
        (pullbackComp g k).hom.app _ ≫ (pullbackSquareTransport ek N).inv := by
  have hcongr {U V W : Scheme.{u}} (φ : U ⟶ V) {r s : V ⟶ W} (p : r = s) (M : W.Modules) :
      (pullback φ).map ((pullbackCongr p).hom.app M) ≫ (pullbackComp φ s).hom.app M =
        (pullbackComp φ r).hom.app M ≫ eqToHom (by rw [p]) := by
    subst s
    simp [pullbackCongr]
  have hcongr_inv {U V W : Scheme.{u}} {r s : U ⟶ V} (p : r = s) (φ : V ⟶ W) (M : W.Modules) :
      (pullbackCongr p).inv.app ((pullback φ).obj M) ≫ (pullbackComp r φ).hom.app M =
        (pullbackComp s φ).hom.app M ≫ eqToHom (by rw [p]) := by
    subst s
    simp [pullbackCongr]
  have hpent_inv {U V W Z : Scheme.{u}} (α : U ⟶ V) (β : V ⟶ W) (γ : W ⟶ Z) (M : Z.Modules) :
      (pullbackComp α β).inv.app ((pullback γ).obj M) ≫
        (pullback α).map ((pullbackComp β γ).hom.app M) ≫
        (pullbackComp α (β ≫ γ)).hom.app M =
      (pullbackComp (α ≫ β) γ).hom.app M ≫ eqToHom (by simp) := by
    rw [Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app α β γ M]
    simp only [Iso.inv_hom_id_app_assoc]
  have hpent_map_inv {U V W Z : Scheme.{u}} (α : U ⟶ V) (β : V ⟶ W) (γ : W ⟶ Z) (M : Z.Modules) :
      (pullback α).map ((pullbackComp β γ).inv.app M) ≫
        (pullbackComp α β).hom.app ((pullback γ).obj M) ≫
        (pullbackComp (α ≫ β) γ).hom.app M =
      (pullbackComp α (β ≫ γ)).hom.app M ≫ eqToHom (by simp) := by
    have h0 := Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app α β γ M
    have h1 : (pullbackComp α β).hom.app ((pullback γ).obj M) ≫
          (pullbackComp (α ≫ β) γ).hom.app M =
        (pullback α).map ((pullbackComp β γ).hom.app M) ≫
          (pullbackComp α (β ≫ γ)).hom.app M ≫ eqToHom (by simp) := by
      rw [← Category.assoc, h0]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [h1, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hu_inv {U V : Scheme.{u}} {r s : U ⟶ V} (p : r = s) :
      (pullbackObjUnitIso s).inv =
        (pullbackObjUnitIso r).inv ≫ (pullbackCongr p).hom.app (𝟙_ V.Modules) := by
    subst s
    simp [pullbackCongr]
  have hcore (M : P.Modules) (x₀ : 𝟙_ X.Modules ⟶ (pullback a).obj M) :
      (pullbackObjUnitIso q').inv ≫
        (pullback q').map (pullbackObjUnitIso j).inv ≫
        (pullback q').map ((pullback j).map x₀) ≫
        (pullback q').map ((pullbackComp j a).hom.app M) ≫
        (pullback q').map ((pullbackCongr wa.symm).hom.app M) ≫
        (pullback q').map ((pullbackComp a' h).inv.app M) ≫
        (pullbackComp q' a').hom.app ((pullback h).obj M) ≫
        (pullbackCongr w'.symm).hom.app ((pullback h).obj M) ≫
        (pullbackComp k' i').inv.app ((pullback h).obj M) =
      (pullbackObjUnitIso g).inv ≫
        (pullback g).map (pullbackObjUnitIso q).inv ≫
        (pullback g).map ((pullback q).map x₀) ≫
        (pullback g).map ((pullbackComp q a).hom.app M) ≫
        (pullback g).map ((pullbackCongr w.symm).hom.app M) ≫
        (pullback g).map ((pullbackComp k i).inv.app M) ≫
        (pullbackComp g k).hom.app ((pullback i).obj M) ≫
        (pullbackCongr ek).inv.app ((pullback i).obj M) ≫
        (pullbackComp k' g').inv.app ((pullback i).obj M) ≫
        (pullback k').map ((pullbackComp g' i).hom.app M) ≫
        (pullback k').map ((pullbackCongr wi).hom.app M) ≫
        (pullback k').map ((pullbackComp i' h).inv.app M) := by
    rw [← cancel_mono ((pullback k').map ((pullbackComp i' h).hom.app M)),
      ← cancel_mono ((pullbackComp k' (i' ≫ h)).hom.app M)]
    simp only [Category.assoc]
    slice_lhs 9 11 => rw [hpent_inv k' i' h M]
    slice_lhs 8 9 =>
      rw [Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app w'.symm h M]
    slice_lhs 6 8 => rw [hpent_map_inv q' a' h M]
    slice_lhs 5 6 => rw [hcongr q' wa.symm M]
    slice_lhs 4 5 =>
      rw [Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app q' j a M]
    slice_lhs 3 4 =>
      rw [← Functor.comp_map (pullback j) (pullback q') x₀, (pullbackComp q' j).hom.naturality x₀]
    slice_lhs 1 3 => rw [Scheme.Modules.pullbackObjUnitIso_inv_comp q' j]
    slice_lhs 1 1 => rw [hu_inv wq]
    slice_lhs 2 3 => rw [← (pullbackCongr wq).hom.naturality x₀]
    slice_lhs 3 4 => rw [Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app wq a M]
    slice_rhs 12 13 =>
      rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
    simp only [Category.id_comp, Category.assoc]
    slice_rhs 11 12 => rw [hcongr k' wi M]
    slice_rhs 9 11 => rw [hpent_inv k' g' i M]
    slice_rhs 8 9 => rw [hcongr_inv ek i M]
    slice_rhs 6 8 => rw [hpent_map_inv g k i M]
    slice_rhs 5 6 => rw [hcongr g w.symm M]
    slice_rhs 4 5 =>
      rw [Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app g q a M]
    slice_rhs 3 4 =>
      rw [← Functor.comp_map (pullback q) (pullback g) x₀, (pullbackComp g q).hom.naturality x₀]
    slice_rhs 1 3 => rw [Scheme.Modules.pullbackObjUnitIso_inv_comp g q]
    simp only [Category.assoc, CategoryTheory.eqToHom_trans]
  dsimp only
  have hι1 : ((pullback k').mapIso i'.conormalObjIsoPullbackKer.symm).hom =
      (pullback k').map i'.conormalObjIsoPullbackKer.inv := rfl
  have hι2 : ((pullback k').mapIso i'.conormalObjIsoPullbackKer).hom =
      (pullback k').map i'.conormalObjIsoPullbackKer.hom := rfl
  have hι3 : ((pullback k).mapIso i.conormalObjIsoPullbackKer.symm).hom =
      (pullback k).map i.conormalObjIsoPullbackKer.inv := rfl
  have hcancel' : (pullbackComp k' i').inv.app i'.ker.sheaf ≫
      (pullback k').map i'.conormalObjIsoPullbackKer.inv ≫
      (pullback k').map i'.conormalObjIsoPullbackKer.hom =
      (pullbackComp k' i').inv.app i'.ker.sheaf := by
    have h0 : (pullback k').map i'.conormalObjIsoPullbackKer.inv ≫
        (pullback k').map i'.conormalObjIsoPullbackKer.hom = 𝟙 _ :=
      ((pullback k').mapIso i'.conormalObjIsoPullbackKer).inv_hom_id
    rw [h0]
    exact Category.comp_id _
  have hcancel : (pullback g' ⋙ pullback k').map i.conormalObjIsoPullbackKer.inv ≫
      (pullback k').map ((pullback g').map i.conormalObjIsoPullbackKer.hom) ≫
      (pullback k').map ((pullbackComp g' i).hom.app i.ker.sheaf) =
      (pullback k').map ((pullbackComp g' i).hom.app i.ker.sheaf) := by
    have h0 : (pullback g' ⋙ pullback k').map i.conormalObjIsoPullbackKer.inv ≫
        (pullback k').map ((pullback g').map i.conormalObjIsoPullbackKer.hom) = 𝟙 _ :=
      ((pullback k').mapIso ((pullback g').mapIso i.conormalObjIsoPullbackKer)).inv_hom_id
    rw [← Category.assoc, h0]
    exact Category.id_comp _
  have hN : (pullback k').map N.hom ≫ (pullback k').map i'.conormalObjIsoPullbackKer.hom =
      (pullback k').map ((pullback g').map i.conormalObjIsoPullbackKer.hom) ≫
        (pullback k').map ((pullbackComp g' i).hom.app _) ≫
        (pullback k').map ((pullbackCongr wi).hom.app _) ≫
        (pullback k').map ((pullbackComp i' h).inv.app _) ≫
        (pullback k').map ((pullback i').map f) := by
    rw [← (pullback k').map_comp (f := N.hom) (g := i'.conormalObjIsoPullbackKer.hom), ← hf]
    simp only [Functor.map_comp]
  rw [← cancel_mono ((pullback k').mapIso i'.conormalObjIsoPullbackKer).hom]
  rw [hx, pullbackSquareTransport_inv ek N]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, hι1, hι2, hι3,
    Functor.map_comp, Category.assoc]
  slice_lhs 10 12 => rw [hcancel']
  slice_lhs 7 8 =>
    rw [← Functor.comp_map (pullback a') (pullback q') f, (pullbackComp q' a').hom.naturality f]
  slice_lhs 8 9 => rw [(pullbackCongr w'.symm).hom.naturality f]
  slice_lhs 9 10 => rw [(pullbackComp k' i').inv.naturality f]
  slice_rhs 11 12 => rw [hN]
  slice_rhs 7 8 =>
    rw [← Functor.comp_map (pullback k) (pullback g) i.conormalObjIsoPullbackKer.inv,
      (pullbackComp g k).hom.naturality i.conormalObjIsoPullbackKer.inv]
  slice_rhs 8 9 => rw [(pullbackCongr ek).inv.naturality i.conormalObjIsoPullbackKer.inv]
  slice_rhs 9 10 => rw [(pullbackComp k' g').inv.naturality i.conormalObjIsoPullbackKer.inv]
  slice_rhs 10 12 => rw [hcancel]
  have hc := hcore i.ker.sheaf x
  simpa only [Functor.comp_map, Category.assoc] using
    congrArg (· ≫ (pullback k').map ((pullback i').map f)) hc

end HodgeAtoms
