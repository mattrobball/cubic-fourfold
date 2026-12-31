module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_open_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_realize_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_open_mate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.chartPullback_mate
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "ModE[" T "]" => SheafOfModules.{1} (ringCatSheaf
  (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
local notation "E[" U "]" => etaleZariskiRingedToposMorphism U
local notation "L[" U "]" => nativeZariskiModuleLift U
set_option quotPrecheck false in
local notation "η[" T ", " M ", " W ", " s "]" =>
  ((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app
    ((nativeZariskiPresheafLift T).obj M)).app (op (AsSmall.equiv.functor.obj W)) (ULift.up s)

set_option quotPrecheck false in
local notation "Z[" T "]" => SheafOfModules.{1} (ringCatSheaf
  (zariskiLiftedCommRingSheaf.{0,1} T).1)
/-- Transpose a comparison that factors through a fixed target map. -/
theorem realizationMate_postcomp {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) {X Y : C} {M N Q : D}
    (c : L.obj X ⟶ M) (f : M ⟶ N) (l : X ⟶ Y) (l' : N ⟶ Q)
    (k : Y ⟶ R.obj Q) (α : M ⟶ Q)
    (ha : α = f ≫ l') (hk : a.homEquiv X Q (c ≫ α) = l ≫ k) :
    l ≫ k = a.homEquiv X N (c ≫ f) ≫ R.map l' := by
  rw [← hk, ha, ← Category.assoc, Adjunction.homEquiv_naturality_right]

universe u
attribute [local irreducible] Sheaf.modulePullbackDirectImageAdjunction
  Sheaf.modulePullback
  inducedEtaleRingedToposMorphism

open HodgeAtoms.SchemeEtaleZariski in
/-- A comparison with the lifted differential is determined on the sections
coming from the native module before sheafification. -/
theorem schemeOpenRealization_nativeMate {T' T : Scheme.{u}} (g : T' ⟶ T)
    (M : T.Modules) (N : T'.Modules)
    {P : SheafOfModules.{u + 1} (ringCatSheaf
      (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)}
    {Q : SheafOfModules.{u + 1} (ringCatSheaf
      (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)} :
    let R := Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
    ∀ (d : (Scheme.Modules.pullback g).obj M ⟶ N)
      (l : (nativeZariskiModuleLift T).obj M ⟶ P)
      (l' : (nativeZariskiModuleLift T').obj N ⟶ Q) (k : P ⟶ R.obj Q),
    ∀ (α : (nativeZariskiModuleLift T').obj ((Scheme.Modules.pullback g).obj M) ⟶ Q),
    α = (nativeZariskiModuleLift T').map d ≫ l' →
    (Sheaf.modulePullbackDirectImageAdjunction _ _
      (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).homEquiv
        ((nativeZariskiModuleLift T).obj M) Q
      ((nativeZariskiLift_pullback g).app M ≫ α) =
      l ≫ k →
    ∀ (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ) (s : ((nativeZariskiPresheafLift T).obj M).obj U),
      let V : T.Opens := AsSmall.equiv.inverse.obj U.unop
      let W := op ((AsSmall.equiv : T'.Opens ≌ AsSmall.{u + 1} T'.Opens).functor.obj (g ⁻¹ᵁ V))
      let t := ULift.up.{u+1} (d.val.app (op (g ⁻¹ᵁ V)) (g.pullbackSections M V s.down))
      k.val.app U (l.val.app U (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app
        ((nativeZariskiPresheafLift T).obj M)).app U s)) =
        l'.val.app W (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app
          ((nativeZariskiPresheafLift T').obj N)).app W t) := by
  intro R d l l' k α ha hk0 U s V W t
  have h := realizationMate_postcomp (Sheaf.modulePullbackDirectImageAdjunction _ _
    (zariskiLiftedRingedToposMorphism.{u, u + 1} g))
    (X := (nativeZariskiModuleLift T).obj M) (Y := P)
    (M := (nativeZariskiModuleLift T').obj ((Scheme.Modules.pullback g).obj M))
    (N := (nativeZariskiModuleLift T').obj N) (Q := Q)
    ((nativeZariskiLift_pullback g).app M) ((nativeZariskiModuleLift T').map d)
    l l' k α ha hk0
  have hn := stackProjectiveBundle_nativeMate_apply_eq g M N d U s
  have ht := congrArg (fun z => l'.val.app W z) hn
  have hk := congrArg (fun f => f.val.app U
    (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app
        ((nativeZariskiPresheafLift T).obj M)).app U s)) h
  exact Eq.trans hk ht

set_option cleanup.letToHave false in
/-- A commuting square of lifted maps gives the prescribed action on the sections
of the two realizations. -/
theorem schemeOpenRealization_compare {U V : Scheme.{0}} (g : V ⟶ U)
    {M : U.Modules} {N : V.Modules} {A : ModE[U]} {B : ModE[V]}
    (R : schemeOpenRealization M A) (S : schemeOpenRealization N B)
    (d : (Scheme.Modules.pullback g).obj M ⟶ N) :
    ∀ (k : (Sheaf.moduleDirectImage (E[U])).obj A ⟶ (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{0,1} g)).obj ((Sheaf.moduleDirectImage (E[V])).obj B))
      (α : (L[V]).obj ((Scheme.Modules.pullback g).obj M) ⟶ ((Sheaf.moduleDirectImage (E[V])).obj B)),
    α = (L[V]).map d ≫ S.lift.hom →
    (Sheaf.modulePullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{0,1} g)).homEquiv ((L[U]).obj M) ((Sheaf.moduleDirectImage (E[V])).obj B) ((nativeZariskiLift_pullback g).app M ≫ α) =
      (Sheaf.modulePullbackDirectImageAdjunction _ _ (E[U])).homEquiv
        ((L[U]).obj M) A R.iso.hom ≫ k →
    ∀ (W : U.Opens) (s : Γ(M, W)),
      S.sections (g ⁻¹ᵁ W) (d.app (g ⁻¹ᵁ W) (g.pullbackSections M W s)) =
        k.val.app (op (AsSmall.equiv.functor.obj W)) (R.sections W s) := by

  intro k α ha hk W s
  let T := op ((AsSmall.equiv : U.Opens ≌ AsSmall.{1} U.Opens).functor.obj W)
  have base := schemeOpenRealization_nativeMate g M N (P := (Sheaf.moduleDirectImage (E[U])).obj A) (Q := (Sheaf.moduleDirectImage (E[V])).obj B) d R.lift.hom S.lift.hom k α
  have base2 := base ha
  have inter := base2 (hk.trans (congrArg (fun x => x ≫ k) R.adj))
  let x : ((nativeZariskiPresheafLift U).obj M).obj T := ULift.up s
  have h := inter T x
  have hs := S.unit (g ⁻¹ᵁ W) (d.app (g ⁻¹ᵁ W) (g.pullbackSections M W s))
  have hr := congrArg (fun z => k.val.app T z) (R.unit W s)
  exact hs.symm.trans (h.symm.trans hr)

end HodgeAtoms.Stack
