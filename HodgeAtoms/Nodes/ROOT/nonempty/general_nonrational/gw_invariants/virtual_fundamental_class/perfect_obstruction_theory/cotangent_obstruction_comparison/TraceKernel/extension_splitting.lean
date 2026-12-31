module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.local_splitting
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction
public section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite Simplicial
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Sheaf

open PresheafOfModulesOfCommRing
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- To compare maps out of the restriction of differentials it suffices to
compare values on differentials of sections on the slice. -/
theorem traceKernel_over_differentials_ext
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B : Sheaf J CommRingCat.{u}} (a : A ⟶ B)
    (V : C) [HasWeakSheafify (J.over V) AddCommGrpCat.{u}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [(J.over V).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    {M : SheafOfModules.{u} ((ringCatSheaf B).over V)}
    {x y : (sheafDifferentialPair a).1.over V ⟶ M}
    (h : ∀ (T : (Over V)ᵒᵖ) (t : B.obj.obj ((Over.forget V).op.obj T)),
      x.val.app T ((sheafDifferentialPair a).2.d t) =
      y.val.app T ((sheafDifferentialPair a).2.d t)) : x = y := by
  let e := sheafDifferentialPairOverIso a V
  let b := (J.overPullback CommRingCat.{u} V).map a
  apply (cancel_epi e.inv).mp
  apply (sheafDifferentialPair_universal b M).injective
  apply PresheafOfModulesOfCommRing.Derivation.ext
  funext T
  apply AddMonoidHom.ext
  intro t
  have he := sheafDifferentialPairOverIso_inv_d a V T t
  exact (congrArg (x.val.app T) he).trans ((h T t).trans (congrArg (y.val.app T) he.symm))

/-- A local algebra section splits the differential extension. The
difference with any other lift is given by inclusion of the ideal. -/
theorem traceKernel_extension_splitting
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B : Sheaf J CommRingCat.{u}} {a : A ⟶ B}
    {G X : SheafOfModules.{u} (ringCatSheaf B)}
    (E : Stacks.Deformation.AlgebraExtension a G)
    (i : G ⟶ X) (q : X ⟶ (sheafDifferentialPair a).1)
    (D : Derivation' ((SheafOfModules.restrictScalars
      ((sheafCompose J (forget₂ CommRingCat RingCat)).map E.reduction)).obj X).val E.algebraMap.hom)
    (hi : ∀ U m, D.d (E.incl (U := U) m) = i.val.app U m)
    (hq : ∀ U t, q.val.app U (D.d t) = (sheafDifferentialPair a).2.d (E.reduction.hom.app U t))
    (V : C) [HasWeakSheafify (J.over V) AddCommGrpCat.{u}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [(J.over V).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] :
    let F := J.overPullback CommRingCat.{u} V
    ∀ (s : F.obj B ⟶ F.obj E.extension),
    s ≫ F.map E.reduction = 𝟙 _ → F.map a ≫ s = F.map E.algebraMap →
    ∃ l : (sheafDifferentialPair a).1.over V ⟶ X.over V,
      l ≫ q.over V = 𝟙 _ ∧
      ∀ (T : (Over V)ᵒᵖ) (x : B.obj.obj ((Over.forget V).op.obj T)),
        l.val.app T ((sheafDifferentialPair a).2.d x) = D.d (s.hom.app T x) ∧
        ∀ (y : E.extension.obj.obj ((Over.forget V).op.obj T)) m,
          @Sub.sub (E.extension.obj.obj ((Over.forget V).op.obj T)) _ y (s.hom.app T x) = E.incl m →
          D.d y - D.d (s.hom.app T x) =
            i.val.app ((Over.forget V).op.obj T) m := by
  intro F s hr hg
  obtain ⟨l, hl⟩ := traceKernel_local_splitting a E.algebraMap E.reduction D V s hr hg
  refine ⟨l, traceKernel_over_differentials_ext a V ?_, fun T x => ⟨hl T x, ?_⟩⟩
  · intro T x
    let U := (Over.forget V).op.obj T
    have he : E.reduction.hom.app U (s.hom.app T x) = x := congrArg (fun k => k.hom.app T x) hr
    exact (congrArg (q.val.app U) (hl T x)).trans
      ((hq U _).trans (congrArg (fun z => (sheafDifferentialPair a).2.d z) he))
  · intro y m hm
    exact (map_sub D.d y (s.hom.app T x)).symm.trans
      ((congrArg (fun t => D.d t) hm).trans (hi _ m))

end HodgeAtoms.Stack
