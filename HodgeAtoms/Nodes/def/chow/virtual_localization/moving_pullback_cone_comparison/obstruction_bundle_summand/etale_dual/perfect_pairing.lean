module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.pullback_dual.pairing
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.SheafifiedComparisonEtale

public section

open CategoryTheory MonoidalCategory Opposite TauCeti

namespace HodgeAtoms.Stack

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A natural bilinear pairing `N × M → P` of sheaves of modules identifies `N` with the sheaf of
maps from `M` to `P` when, on a cover, `M` has finitely many sections that generate it and on which
the values of the pairing can be prescribed uniquely. -/
theorem iso_ihom_of_section_pairing_eval
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (M N P : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))
    (b : ∀ U : C, N.val.obj (op U) → (M.val.obj (op U) ⟶ P.val.obj (op U)))
    (ha : ∀ U s t x, b U (s + t) x = b U s x + b U t x)
    (hs : ∀ U (r : R.obj.obj (op U)) s x, b U (r • s) x = r • b U s x)
    (hn : ∀ {U V : C} (f : V ⟶ U) s x,
      b V (N.val.map f.op s) (M.val.map f.op x) = P.val.map f.op (b U s x))
    {ι : Type u} (X : ι → C) (hX : J.CoversTop X)
    (hf : ∀ i, ∃ (n : ℕ) (m : Fin n → ↥(M.val.obj (op (X i)))), ∀ (V : C) (f : V ⟶ X i),
      Function.Surjective (fun c : Fin n → ↥(R.obj.obj (op V)) =>
        ∑ k, (c k • (show ↥(M.val.obj (op V)) from M.val.map f.op (m k)))) ∧
      Function.Bijective (fun s : ↥(N.val.obj (op V)) => fun k => b V s (M.val.map f.op (m k)))) :
    ∃ e : N ≅ (ihom M).obj P, ∀ (V : C) (s : N.val.obj (op V)) (x : M.val.obj (op V)),
      (M.ihomObjEquiv P V (e.hom.val.app (op V) s)).val.app (op (Over.mk (𝟙 V))) x = b V s x := by
  obtain ⟨e, he, -⟩ := existsUnique_ihom_of_section_pairing R M N P b ha hs hn
  suffices h : IsIso e from ⟨asIso e, he⟩
  refine Stacks.SheafOfModules.isIso_of_bijective_app_of_coversTop hX e fun i V f => ?_
  obtain ⟨n, m, hm⟩ := hf i
  let mV : Fin n → ↥(M.val.obj (op V)) := fun k => M.val.map f.op (m k)
  -- a map is determined by its values on the generating sections
  have hext (h h' : ↥(((ihom M).obj P).val.obj (op V)))
      (H : ∀ k, (M.ihomObjEquiv P V h).val.app (op (Over.mk (𝟙 V))) (mV k) =
        (M.ihomObjEquiv P V h').val.app (op (Over.mk (𝟙 V))) (mV k)) : h = h' := by
    apply (M.ihomObjEquiv P V).injective
    ext W x
    let g : W.unop ⟶ Over.mk (𝟙 V) := Over.homMk W.unop.hom (Category.comp_id _)
    have hval (φ : M.over V ⟶ P.over V) (k : Fin n) :
        φ.val.app W (M.val.map (W.unop.hom ≫ f).op (m k)) =
          P.val.map W.unop.hom.op (φ.val.app (op (Over.mk (𝟙 V))) (mV k)) := by
      have h1 := PresheafOfModules.naturality_apply φ.val g.op (mV k)
      refine Eq.trans ?_ h1
      exact congrArg (fun z => φ.val.app W z) (M.val.map_comp_apply f.op W.unop.hom.op (m k))
    obtain ⟨c, hc⟩ := (hm W.unop.left (W.unop.hom ≫ f)).1 x
    have hlin (φ : M.over V ⟶ P.over V) : φ.val.app W x =
        ∑ k, (c k • (show ↥(P.val.obj (op W.unop.left)) from
          P.val.map W.unop.hom.op (φ.val.app (op (Over.mk (𝟙 V))) (mV k)))) := by
      rw [← hc]
      refine (map_sum (φ.val.app W).hom _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
      exact (map_smul (φ.val.app W).hom (c k) _).trans (congrArg (c k • ·) (hval φ k))
    refine (hlin _).trans (Eq.trans ?_ (hlin _).symm)
    exact Finset.sum_congr rfl fun k _ => congrArg (fun z => c k • (show ↥(P.val.obj
      (op W.unop.left)) from P.val.map W.unop.hom.op z)) (H k)
  refine ⟨fun s s' hss => ?_, fun h => ?_⟩
  · refine (hm V f).2.1 (funext fun k => ?_)
    exact (he V s (mV k)).symm.trans ((congrArg (fun z => (M.ihomObjEquiv P V z).val.app
      (op (Over.mk (𝟙 V))) (mV k)) hss).trans (he V s' (mV k)))
  · obtain ⟨s, hs'⟩ := (hm V f).2.2
      (fun k => (M.ihomObjEquiv P V h).val.app (op (Over.mk (𝟙 V))) (mV k))
    exact ⟨s, hext _ _ fun k => (he V s (mV k)).trans (congrFun hs' k)⟩

theorem nonempty_iso_ihom_of_section_pairing
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (M N P : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))
    (b : ∀ U : C, N.val.obj (op U) → (M.val.obj (op U) ⟶ P.val.obj (op U)))
    (ha : ∀ U s t x, b U (s + t) x = b U s x + b U t x)
    (hs : ∀ U (r : R.obj.obj (op U)) s x, b U (r • s) x = r • b U s x)
    (hn : ∀ {U V : C} (f : V ⟶ U) s x,
      b V (N.val.map f.op s) (M.val.map f.op x) = P.val.map f.op (b U s x))
    {ι : Type u} (X : ι → C) (hX : J.CoversTop X)
    (hf : ∀ i, ∃ (n : ℕ) (m : Fin n → ↥(M.val.obj (op (X i)))), ∀ (V : C) (f : V ⟶ X i),
      Function.Surjective (fun c : Fin n → ↥(R.obj.obj (op V)) =>
        ∑ k, (c k • (show ↥(M.val.obj (op V)) from M.val.map f.op (m k)))) ∧
      Function.Bijective (fun s : ↥(N.val.obj (op V)) => fun k => b V s (M.val.map f.op (m k)))) :
    Nonempty (N ≅ (ihom M).obj P) := by
  obtain ⟨e, -⟩ := iso_ihom_of_section_pairing_eval R M N P b ha hs hn X hX hf
  exact ⟨e⟩

end HodgeAtoms.Stack
