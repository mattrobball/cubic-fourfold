module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.diagonal_square_cells
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalHomologyIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option quotPrecheck false
local notation "Rep" U:arg => (schemeStack U).toSchPseudofunctor
set_option hygiene false in
local notation "Fst" q:max => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
set_option hygiene false in
local notation "Snd" q:max => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q

/-- Two maps over the same base which coincide on a subscheme give a
square to the relative diagonal. Both projections are also identified
after the identity pullback in the difference comparison. -/
theorem traceKernel_scheme_pair_square {U V Y S : Scheme.{u}}
    (i : U ⟶ V) (z : Y ⟶ S) (t : U ⟶ Y) (g k : V ⟶ Y)
    (hg : i ≫ g = t) (hk : i ≫ k = t) (h : g ≫ z = k ≫ z) :
    let q : Rep Y ⟶ Rep S := schemeStackMap z
    let δ := relativeStackDiagonal.{u,u+1} (C := Scheme.{u}) q
    ∃ (l : Rep V ⟶ (twoFibreProductStack q q).toSchPseudofunctor)
      (_ : schemeStackMap t ≫ δ ≅ schemeStackMap i ≫ l),
      Nonempty (l ≫ Fst q ≅ schemeStackMap g) ∧
      Nonempty (l ≫ Snd q ≅ schemeStackMap k) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Rep V) (G := Rep Y))
        (schemeStackMap g) (schemeStackMap (𝟙 V) ≫ l ≫ Fst q)) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Rep V) (G := Rep Y))
        (schemeStackMap k) (schemeStackMap (𝟙 V) ≫ l ≫ Snd q)) := by
  intro q δ
  have base : schemeStackMap g ≫ q = schemeStackMap k ≫ q :=
    (schemeStackMap_comp_eq g z).symm.trans ((congrArg schemeStackMap h).trans
      (schemeStackMap_comp_eq k z))
  obtain ⟨l, eg, ek, -⟩ := (twoFibreProduct_universal.{u,u+1,u,u+1}
    (C := Scheme.{u}) q q (Rep V)).1 (schemeStackMap g) (schemeStackMap k) (eqToIso base)
  let d := (twoFibreProduct_universal.{u,u+1,u,u+1} (C := Scheme.{u}) q q (Rep Y)).1
    (𝟙 _) (𝟙 _) (Iso.refl _)
  have proj (p : (twoFibreProductStack q q).toSchPseudofunctor ⟶ Rep Y)
      (e : δ ≫ p ≅ 𝟙 (Rep Y)) (a : V ⟶ Y) (ha : i ≫ a = t) (ea : l ≫ p ≅ schemeStackMap a) :
      (schemeStackMap t ≫ δ) ≫ p ≅ (schemeStackMap i ≫ l) ≫ p :=
    (α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ e ≪≫ (ρ_ _) ≪≫
      eqToIso ((congrArg schemeStackMap ha.symm).trans (schemeStackMap_comp_eq i a)) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap i) ea.symm ≪≫ (α_ _ _ _).symm
  obtain ⟨σ, -, -⟩ := exists_iso_of_whiskerRight_isos (𝓑 := SchPseudofunctor.{u})
    (comm := twoFibreProductComm.{u,u+1} q q)
    (μA := proj (Fst q) d.choose_spec.choose g hg eg)
    (μB := proj (Snd q) d.choose_spec.choose_spec.choose k hk ek)
    (twoFibreProduct_universal.{u,u+1,u,u+1} (C := Scheme.{u}) q q (Rep U)).2
    ((subsingleton_strongTrans_hom_schemeStack _ _).elim _ _)
  have unit (a : V ⟶ Y) : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Rep V) (G := Rep Y))
        (schemeStackMap a) (schemeStackMap (𝟙 V) ≫ schemeStackMap a) :=
    eqToIso ((congrArg schemeStackMap (Category.id_comp a).symm).trans (schemeStackMap_comp_eq _ _))
  exact ⟨l, σ, ⟨eg⟩, ⟨ek⟩, ⟨unit g ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap (𝟙 V)) eg.symm⟩,
    ⟨unit k ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap (𝟙 V)) ek.symm⟩⟩

end HodgeAtoms.Stack
