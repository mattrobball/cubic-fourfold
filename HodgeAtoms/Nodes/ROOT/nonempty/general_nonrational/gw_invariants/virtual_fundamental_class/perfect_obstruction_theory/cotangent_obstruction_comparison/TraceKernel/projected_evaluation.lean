module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.extension_splitting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.fibre_over_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.projected_lifts

public section

open CategoryTheory Opposite Stacks.Deformation
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

/-- If splittings of the restriction of an algebra extension along a map of algebras give
splittings of a map of modules, then lifts to the original extension do so as well, with
formulas that involve only sections of the original extension. -/
theorem traceKernel_projected_evaluation
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B R : Sheaf J CommRingCat.{w}} (a : A ⟶ B) (g : B ⟶ R)
    {M : SheafOfModules.{w} (ringCatSheaf R)}
    (P : AlgebraExtension (a ≫ g) M)
    (Q : AlgebraExtension a ((SheafOfModules.restrictScalars
        ((sheafCompose J (forget₂ CommRingCat RingCat)).map g)).obj M))
    (h : Q.extension ⟶ P.extension)
    (ha : Q.algebraMap ≫ h = P.algebraMap) (hr : h ≫ P.reduction = Q.reduction ≫ g)
    (hinc : ∀ (U : Cᵒᵖ) (m : M.val.obj U), h.hom.app U (Q.incl (U := U) m) = P.incl m)
    (hpb : IsPullback h Q.reduction P.reduction g) :
    let G := (SheafOfModules.restrictScalars
      ((sheafCompose J (forget₂ CommRingCat RingCat)).map g)).obj M
    ∀ {U V : SheafOfModules.{w} (ringCatSheaf R)} (i' : M ⟶ U) (q : U ⟶ V)
      (e₀ : ∀ L : Cᵒᵖ, (sheafDifferentialPair a).1.val.obj L →+ V.val.obj L)
      (w₀ : ∀ L : Cᵒᵖ, G.val.obj L →+ M.val.obj L)
      (_ : ∀ (L : Cᵒᵖ) (m : M.val.obj L), w₀ L m = m)
      (D : ∀ L : Cᵒᵖ, Q.extension.obj.obj L → U.val.obj L)
      (_ : ∀ (V₀ : C) [HasWeakSheafify (J.over V₀) AddCommGrpCat.{w}]
        [(J.over V₀).WEqualsLocallyBijective AddCommGrpCat.{w}]
        [(J.over V₀).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})],
        let F := J.overPullback CommRingCat.{w} V₀
        ∀ (s : F.obj B ⟶ F.obj Q.extension),
        s ≫ F.map Q.reduction = 𝟙 _ → F.map a ≫ s = F.map Q.algebraMap →
        ∃ t : V.over V₀ ⟶ U.over V₀, t ≫ q.over V₀ = 𝟙 _ ∧
          ∀ (T : (Over V₀)ᵒᵖ) (x : B.obj.obj ((Over.forget V₀).op.obj T)),
            let L := (Over.forget V₀).op.obj T
            (t.val.app T).hom (e₀ L
              ((sheafDifferentialPair a).2.d x)) = D L (s.hom.app T x) ∧
            ∀ (y : Q.extension.obj.obj L) (m : G.val.obj L),
              @Sub.sub (Q.extension.obj.obj L) _ y (s.hom.app T x) = Q.incl m →
              D L y - D L (s.hom.app T x) =
                (i'.val.app L).hom (w₀ L m)),
      ∃ d : ∀ L : Cᵒᵖ, B.obj.obj L → P.extension.obj.obj L → U.val.obj L,
      ∀ (V₀ : C) [HasWeakSheafify (J.over V₀) AddCommGrpCat.{w}]
        [(J.over V₀).WEqualsLocallyBijective AddCommGrpCat.{w}]
        [(J.over V₀).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})],
        let F := J.overPullback CommRingCat.{w} V₀
        ∀ (l : F.obj B ⟶ F.obj P.extension),
        l ≫ F.map P.reduction = F.map g → F.map a ≫ l = F.map P.algebraMap →
        ∃ t : V.over V₀ ⟶ U.over V₀, t ≫ q.over V₀ = 𝟙 _ ∧
          ∀ (T : (Over V₀)ᵒᵖ) (x : B.obj.obj ((Over.forget V₀).op.obj T)),
            let L := (Over.forget V₀).op.obj T
            (t.val.app T).hom (e₀ L
              ((sheafDifferentialPair a).2.d x)) = d L x (l.hom.app T x) ∧
            ∀ (y : P.extension.obj.obj L) (m : M.val.obj L),
              @Sub.sub (P.extension.obj.obj L) _ y (l.hom.app T x) = P.incl m →
              d L x y - d L x (l.hom.app T x) = (i'.val.app L).hom m := by
  dsimp only
  intro U V i' q e₀ w₀ hw D hD
  have hd := (traceKernel_fibre_over_section a g P Q h ha hr hinc hpb).2
  have hinj (L : Cᵒᵖ) : Function.Injective (fun z : Q.extension.obj.obj L =>
      (Q.reduction.hom.app L z, h.hom.app L z)) := by
    intro z z' hz
    have h₁ := congrArg Prod.fst hz
    have h₂ := congrArg Prod.snd hz
    refine sub_eq_zero.1 ((hd L z z' 0 h₁ ?_).trans Q.incl_zero)
    exact (sub_eq_zero.2 h₂).trans P.incl_zero.symm
  obtain ⟨d, hdD⟩ : ∃ d : ∀ L : Cᵒᵖ, B.obj.obj L → P.extension.obj.obj L → U.val.obj L,
      ∀ (L : Cᵒᵖ) (z : Q.extension.obj.obj L),
        d L (Q.reduction.hom.app L z) (h.hom.app L z) = D L z :=
    ⟨fun L x y => Function.extend (fun z : Q.extension.obj.obj L =>
      (Q.reduction.hom.app L z, h.hom.app L z)) (D L) 0 (x, y),
      fun L z => (hinj L).extend_apply (D L) 0 z⟩
  have hdD' (L : Cᵒᵖ) (z : Q.extension.obj.obj L) (x : B.obj.obj L)
      (y : P.extension.obj.obj L) (hx : Q.reduction.hom.app L z = x)
      (hy : h.hom.app L z = y) : d L x y = D L z := by
    subst hx hy
    exact hdD L z
  refine ⟨d, ?_⟩
  intro V₀ _ _ _ l hl hal
  obtain ⟨t, ht, s, hs₁, hs₂, hT⟩ := traceKernel_projected_lifts a g P Q h ha hr hinc hpb
    i' q e₀ w₀ hw D hD V₀ l hl hal
  refine ⟨t, ht, fun T x => ?_⟩
  have hx : Q.reduction.hom.app ((Over.forget V₀).op.obj T) (s.hom.app T x) = x :=
    congrArg (fun k => k.hom.app T x) hs₁
  have hlx : h.hom.app ((Over.forget V₀).op.obj T) (s.hom.app T x) = l.hom.app T x :=
    congrArg (fun k => k.hom.app T x) hs₂
  have hsx := hdD' _ (s.hom.app T x) x (l.hom.app T x) hx hlx
  refine ⟨(hT T x).1.trans hsx.symm, fun y m hy => ?_⟩
  obtain ⟨z, hz₁, hz₂⟩ : ∃ z : Q.extension.obj.obj ((Over.forget V₀).op.obj T),
      Q.reduction.hom.app _ z = x ∧ h.hom.app _ z = y := by
    refine ⟨@Add.add (Q.extension.obj.obj ((Over.forget V₀).op.obj T)) _
      (Q.incl (U := (Over.forget V₀).op.obj T) m) (s.hom.app T x), ?_, ?_⟩
    · refine (map_add (Q.reduction.hom.app _).hom _ _).trans ?_
      exact (congrArg₂ (· + ·) (Q.reduction_incl (U := (Over.forget V₀).op.obj T) m) hx).trans
        (zero_add x)
    · refine (map_add (h.hom.app _).hom _ _).trans ?_
      exact (congrArg₂ (· + ·) ((hinc _ m).trans hy.symm) hlx).trans (sub_add_cancel y _)
  refine (congrArg₂ (· - ·) (hdD' _ z x y hz₁ hz₂) hsx).trans ((hT T x).2 z m hz₁ ?_)
  exact (congrArg (fun k : P.extension.obj.obj ((Over.forget V₀).op.obj T) =>
    @Sub.sub (P.extension.obj.obj ((Over.forget V₀).op.obj T)) _ k (l.hom.app T x)) hz₂).trans hy

end HodgeAtoms.Stack
