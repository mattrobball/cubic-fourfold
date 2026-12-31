module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.with_terminal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.cech_cochain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.section_difference_laws
import TauCeti.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic

public section
open CategoryTheory Limits Opposite
namespace HodgeAtoms.PseudoTorsor

universe w v u

/-- Evaluate the difference cochain on a chart mapping to both members of a pair. -/
theorem difference_on_chart_iff
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasFiniteProducts (WithTerminal C)]
    [HasWeakSheafify J AddCommGrpCat.{w}] [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]
    {F : Sheaf J AddCommGrpCat.{w}} {ι : Type w}
    (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F))
    (U : ι → C) (s : ∀ i, P.sheaf.obj.obj (op (U i))) (b : Fin 2 → ι)
    {V : C} (f : WithTerminal.of V ⟶ ∏ᶜ fun j => WithTerminal.incl.obj (U (b j)))
    (m₀ : V ⟶ U (b 0)) (m₁ : V ⟶ U (b 1))
    (h₀ : f ≫ Pi.π (fun j => WithTerminal.incl.obj (U (b j))) 0 = WithTerminal.incl.map m₀)
    (h₁ : f ≫ Pi.π (fun j => WithTerminal.incl.obj (U (b j))) 1 = WithTerminal.incl.map m₁)
    (a : F.obj.obj (op V)) :
    let A := siteCechPresheaf.obj F
    let U' := WithTerminal.incl.obj ∘ U
    A.map f.op (Pi.π (fun t : Fin 2 → ι => A.obj (op (∏ᶜ fun j => U' (t j)))) b
      ((P.withTerminal F).sectionDifferenceCechCochain U' s)) = a ↔
      abelianSheafToGrpSheafObjEquiv F (op V) (.ofAdd a) •
        P.sheaf.obj.map m₁.op (s (b 1)) = P.sheaf.obj.map m₀.op (s (b 0)) := by
  let A : Sheaf (⊥ : GrothendieckTopology (WithTerminal C)) AddCommGrpCat.{w} :=
    ⟨siteCechPresheaf.obj F, Presheaf.isSheaf_bot _⟩
  let Q := P.withTerminal F
  let U' := WithTerminal.incl.obj ∘ U
  let x (i : Fin 2) := Q.sheaf.obj.map (Pi.π (U' ∘ b) i).op (s (b i))
  let E := abelianSheafToGrpSheafObjEquiv A (op (WithTerminal.of V))
  have hπ : Pi.π (fun t : Fin 2 → ι => A.obj.obj (op (∏ᶜ fun j => U' (t j)))) b
      (Q.sectionDifferenceCechCochain U' s) =
      ((abelianSheafToGrpSheafObjEquiv A _).symm (Q.sectionDifference (x 0) (x 1))).toAdd := by
    unfold sectionDifferenceCechCochain
    erw [← AddCommGrpCat.uliftZMultiplesAddEquiv_comp, Pi.lift_comp_π,
      AddEquiv.apply_symm_apply]
  have hx (i : Fin 2) (m : V ⟶ U (b i))
      (h : f ≫ Pi.π (U' ∘ b) i = WithTerminal.incl.map m) :
      Q.sheaf.obj.map f.op (x i) = P.sheaf.obj.map m.op (s (b i)) := by
    unfold x
    erw [← Functor.map_comp_apply, ← op_comp, h]
    rfl
  intro A₀ U₀
  erw [hπ]
  have he : ∀ y : A.obj.obj (op (∏ᶜ (U' ∘ b))),
      A.obj.map f.op y = a ↔ E (.ofAdd (A.obj.map f.op y)) = E (.ofAdd a) :=
    fun _ => by exact E.injective.eq_iff.symm
  let y := Q.sectionDifference (x 0) (x 1)
  let e := abelianSheafToGrpSheafObjEquiv A (op (∏ᶜ (U' ∘ b)))
  have hmap : E (.ofAdd (A.obj.map f.op (e.symm y).toAdd)) =
      Q.sectionDifference (Q.sheaf.obj.map f.op (x 0)) (Q.sheaf.obj.map f.op (x 1)) := by
    refine (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv A f.op (e.symm y)).symm.trans ?_
    refine Eq.trans ?_ (Q.sectionDifference_laws.2.2.1 f.op (x 0) (x 1))
    exact congrArg (fun z => ((abelianSheafToGrpSheaf _).obj A).obj.map f.op z)
      (e.apply_symm_apply y)
  refine (he (e.symm y).toAdd).trans ?_
  erw [hmap]
  refine (Q.sectionDifference_laws.1 _ _ (E (.ofAdd a))).trans ?_
  have act (v : P.sheaf.obj.obj (op V)) :
      (show Q.sheaf.obj.obj (op (WithTerminal.of V)) from E (.ofAdd a) •
        (show Q.sheaf.obj.obj (op (WithTerminal.of V)) from v)) =
          abelianSheafToGrpSheafObjEquiv F (op V) (.ofAdd a) • v := by
    exact congrArg (fun z => abelianSheafToGrpSheafObjEquiv F (op V) z • v)
      (E.symm_apply_apply (.ofAdd a))
  exact iff_of_eq (congrArg₂ Eq
    ((act (Q.sheaf.obj.map f.op (x 1))).trans (congrArg (fun v => abelianSheafToGrpSheafObjEquiv F (op V)
      (.ofAdd a) • v) (hx 1 m₁ h₁))) (hx 0 m₀ h₀))

end HodgeAtoms.PseudoTorsor

namespace HodgeAtoms.Stack

universe w v u

/-- A coefficient morphism acts on a cochain restricted to a chart by its chart component. -/
theorem map_cochain_chart_value
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasFiniteProducts (WithTerminal C)]
    [HasWeakSheafify J AddCommGrpCat.{w}] [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]
    {F G : Sheaf J AddCommGrpCat.{w}} {ι : Type w} (α : F ⟶ G)
    (U : ι → C) (n : ℕ) (b : Fin (n+1) → ι)
    {V : C} (f : WithTerminal.of V ⟶ ∏ᶜ fun j => WithTerminal.incl.obj (U (b j)))
    (t : ((cechComplexFunctor (WithTerminal.incl.obj ∘ U)).obj (siteCechPresheaf.obj F)).X n) :
    let A := siteCechPresheaf.obj F
    let B := siteCechPresheaf.obj G
    let U' := WithTerminal.incl.obj ∘ U
    B.map f.op (Pi.π (fun k : Fin (n+1) → ι => B.obj (op (∏ᶜ fun j => U' (k j)))) b
      (((cechComplexFunctor U').map (siteCechPresheaf.map α)).f n t)) =
      α.hom.app (op V) (A.map f.op
        (Pi.π (fun k : Fin (n+1) → ι => A.obj (op (∏ᶜ fun j => U' (k j)))) b t)) := by
  let U' := WithTerminal.incl.obj ∘ U
  let θ := siteCechPresheaf.map α
  have h := ConcreteCategory.congr_hom
    (TauCeti.CategoryTheory.cechComplexFunctor_map_f_π U' (siteCechPresheaf.obj F) θ n b) t
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  intro A B U₀
  erw [h]
  exact (ConcreteCategory.congr_hom (θ.naturality f.op) _).symm

/-- Global sections of an abelian sheaf are determined on a covering family. -/
theorem gamma_ext_on_cover
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{w}] [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]
    (F : Sheaf J AddCommGrpCat.{w}) {ι : Type w} (U : ι → C) (hU : J.CoversTop U)
    {x y : (Sheaf.Γ J AddCommGrpCat.{w}).obj F}
    (h : ∀ i, F.ΓRes (op (U i)) x = F.ΓRes (op (U i)) y) : x = y := by
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm.injective
  refine hU.ext F (Sheaf.isLimitConeΓ F) fun i => ?_
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
  erw [AddCommGrpCat.uliftZMultiplesAddEquiv_comp, AddCommGrpCat.uliftZMultiplesAddEquiv_comp,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact h i

end HodgeAtoms.Stack
