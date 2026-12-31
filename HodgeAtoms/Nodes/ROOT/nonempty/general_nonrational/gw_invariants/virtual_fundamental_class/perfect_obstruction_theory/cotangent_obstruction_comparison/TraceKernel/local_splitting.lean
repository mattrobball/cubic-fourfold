module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.inverse_boundary
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction
public section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite Simplicial
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Sheaf

open PresheafOfModulesOfCommRing
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- An algebra section on a slice gives the local lift of differentials
by composing with the derivation of the square-zero extension. -/
theorem traceKernel_local_splitting
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B R : Sheaf J CommRingCat.{u}} (a : A ⟶ B) (g : A ⟶ R) (r : R ⟶ B)
    {X : SheafOfModules.{u} (ringCatSheaf B)}
    (D : Derivation' ((SheafOfModules.restrictScalars
      ((sheafCompose J (forget₂ CommRingCat RingCat)).map r)).obj X).val g.hom)
    (V : C) [HasWeakSheafify (J.over V) AddCommGrpCat.{u}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [(J.over V).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] :
    let F := J.overPullback CommRingCat.{u} V
    ∀ (s : F.obj B ⟶ F.obj R), s ≫ F.map r = 𝟙 _ → F.map a ≫ s = F.map g →
    ∃ l : (sheafDifferentialPair a).1.over V ⟶ X.over V,
      ∀ (T : (Over V)ᵒᵖ) (x : B.obj.obj ((Over.forget V).op.obj T)),
        l.val.app T ((sheafDifferentialPair a).2.d x) = D.d (s.hom.app T x) := by
  intro F s hr hg
  let U := (Over.forget V).op
  have h (T : (Over V)ᵒᵖ) (x : B.obj.obj (U.obj T)) :
      r.hom.app (U.obj T) (s.hom.app T x) = x :=
    congrArg (fun k => k.hom.app T x) hr
  let D₀ (T : (Over V)ᵒᵖ) : R.obj.obj (U.obj T) →+ X.val.obj (U.obj T) := D.d
  let d : Derivation' (R := (F.obj B).obj) (X.over V).val (F.map a).hom :=
    { d := fun {T} => D.d.comp (s.hom.app T).hom.toAddMonoidHom
      d_mul := by
        intro T x y
        have hm (x y : R.obj.obj (U.obj T)) :
            D₀ T (x * y) = r.hom.app (U.obj T) x • D₀ T y +
              r.hom.app (U.obj T) y • D₀ T x := D.d_mul x y
        have hmul : s.hom.app T (x * y) = s.hom.app T x * s.hom.app T y :=
          (s.hom.app T).hom.map_mul x y
        exact (congrArg (D₀ T) hmul).trans ((hm (s.hom.app T x) (s.hom.app T y)).trans
          (congrArg₂ (fun (u v : B.obj.obj (U.obj T)) =>
            u • D₀ T (s.hom.app T y) + v • D₀ T (s.hom.app T x)) (h T x) (h T y)))
      d_map := by
        intro T W f x
        have he : s.hom.app W (B.obj.map (U.map f) x) = R.obj.map (U.map f) (s.hom.app T x) :=
          congrArg (fun k => k x) (s.hom.naturality f)
        exact (congrArg (fun z => D.d z) he).trans (D.d_map (U.map f) _)
      d_app := by
        intro T x
        have he : s.hom.app T (a.hom.app (U.obj T) x) = g.hom.app (U.obj T) x :=
          congrArg (fun k => k.hom.app T x) hg
        exact (congrArg (fun z => D.d z) he).trans (D.d_app x) }
  obtain ⟨l, hl⟩ := (sheafDifferentialPair_universal (F.map a) (X.over V)).surjective d
  let e := sheafDifferentialPairOverIso a V
  refine ⟨e.hom ≫ l, fun T x => ?_⟩
  have he := sheafDifferentialPairOverIso_inv_d a V T x
  have hh := congrArg (fun k => k.val.app T ((sheafDifferentialPair (F.map a)).2.d x))
    (e.inv_hom_id_assoc l)
  rw [← he]
  exact hh.trans (congrArg (fun k => k.d (X := T) x) hl)

end HodgeAtoms.Stack
