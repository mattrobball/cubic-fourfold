module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)


set_option backward.isDefEq.respectTransparency false

/-- Pasting over a scheme base, after identifying pullback by the identity with the identity. -/
theorem relativeDmCotangentDescent_scheme_base_comp
    {B : Scheme.{u}} {M S : StackInGroupoids.{u}}
    (hM : IsDeligneMumford M) (hS : IsAlgebraicStack S)
    (hB : IsAlgebraicStack (schemeStack B))
    (f : St M ⟶ St (schemeStack B)) (p q : St M ⟶ St S)
    (b : St S ⟶ St (schemeStack B))
    (e : 𝟙 (St M) ≫ f ≅ p ≫ b)
    (a : 𝟙 (St M) ≫ p ≅ q ≫ 𝟙 (St S))
    (t : 𝟙 (St M) ≫ f ≅ q ≫ b)
    (F : RelativeDmCotangentPresentation f) (P : RelativeDmCotangentPresentation p)
    (Q : RelativeDmCotangentPresentation q) [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (Ring[M])))] :
    let uM := dmDerivedPullbackIdentityIso M hM
    let i := 𝟙 (St M)
    let j := 𝟙 (St S)
    let c := (RelativeDmCotangentDescent hM hM hB hS f p i b e F P).val
    let d := (RelativeDmCotangentDescent hM hM hS hS p q i j a P Q).val
    let r := (RelativeDmCotangentDescent hM hM hB hS f q i b t F Q).val
    c ≫ uM.inv.app (P.cotangentObject hM hS) ≫ d = r := by
  intro uM i j c d r
  let K := F.cotangentObject hM hB
  let G := dmStackDerivedPullback i hM hM
  let γ := dmDerivedPullbackCompIso i i hM hM hM
  let θ := dmEtaleDerivedTwoMorphism hM hM (Bicategory.leftUnitor i)
  let w : (i ≫ i) ≫ f ≅ q ≫ (j ≫ b) :=
    Bicategory.associator i i f ≪≫ Bicategory.whiskerLeftIso i e ≪≫
      (Bicategory.associator i p b).symm ≪≫ Bicategory.whiskerRightIso a b ≪≫
      Bicategory.associator q j b
  let w' := w ≪≫ Bicategory.whiskerLeftIso q (Bicategory.leftUnitor b)
  have hb := relativeDmCotangentDescent_val_congr_bottom (i ≫ i) (j ≫ b) w F Q hM hM hB hS
    (β := Bicategory.leftUnitor b) (e' := w') rfl
  have hl := relativeDmCotangentDescent_val_congr_left (i ≫ i) b w' F Q hM hM hB hS
    (α := Bicategory.leftUnitor i) (e' := t) (iso_to_schemeStack_eq (S := M) (T := B) _ _)
  have he : γ.hom.app K ≫ G.map c ≫ d = θ.hom.app K ≫ r :=
    (relativeDmCotangentDescent_comp hM hM hM hB hS hS
      (g := i) (h := b) (g' := i) (h' := j) (e := e) (e' := a) F P Q).symm.trans (hb.trans hl.symm)
  have hu : θ.hom.app K = γ.hom.app K ≫ uM.hom.app (G.obj K) := by
    have h := congrArg (fun z => z.hom.app K) (dmEtaleDerivedPullbackLeftUnit hM hM i)
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at h
    change θ.hom.app K = γ.hom.app K ≫ uM.hom.app (G.obj K) ≫ 𝟙 _ at h
    rw [Category.comp_id] at h
    exact h
  have hn : c ≫ uM.inv.app (P.cotangentObject hM hS) = uM.inv.app (G.obj K) ≫ G.map c :=
    uM.inv.naturality c
  rw [hu, Category.assoc] at he
  have hh := (cancel_epi (γ.hom.app K)).mp he
  rw [← Category.assoc, hn, Category.assoc, hh, Iso.inv_hom_id_app_assoc]

end HodgeAtoms.Stack
