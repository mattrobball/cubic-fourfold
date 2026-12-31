module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.extension_splitting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.fibre_over_section

public section

open CategoryTheory Opposite Stacks.Deformation
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

/-- If splittings of the restriction of an algebra extension along a map of algebras give
splittings of a map of modules, then so do lifts to the original extension, with the same
formulas on differentials and on differences. -/
theorem traceKernel_projected_lifts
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
      ∀ (V₀ : C) [HasWeakSheafify (J.over V₀) AddCommGrpCat.{w}]
        [(J.over V₀).WEqualsLocallyBijective AddCommGrpCat.{w}]
        [(J.over V₀).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})],
        let F := J.overPullback CommRingCat.{w} V₀
        ∀ (l : F.obj B ⟶ F.obj P.extension),
        l ≫ F.map P.reduction = F.map g → F.map a ≫ l = F.map P.algebraMap →
        ∃ t : V.over V₀ ⟶ U.over V₀, t ≫ q.over V₀ = 𝟙 _ ∧
          ∃ s : F.obj B ⟶ F.obj Q.extension,
            s ≫ F.map Q.reduction = 𝟙 _ ∧ s ≫ F.map h = l ∧
            ∀ (T : (Over V₀)ᵒᵖ) (x : B.obj.obj ((Over.forget V₀).op.obj T)),
              let L := (Over.forget V₀).op.obj T
              (t.val.app T).hom (e₀ L
                ((sheafDifferentialPair a).2.d x)) = D L (s.hom.app T x) ∧
              ∀ (y : Q.extension.obj.obj L) (m : M.val.obj L),
                Q.reduction.hom.app L y = x →
                @Sub.sub (P.extension.obj.obj L) _ (h.hom.app L y) (l.hom.app T x) =
                  P.incl m →
                D L y - D L (s.hom.app T x) = (i'.val.app L).hom m := by
  dsimp only
  intro U V i' q e₀ w₀ hw D hD V₀ _ _ _ l hl hal
  obtain ⟨hs, hd⟩ := traceKernel_fibre_over_section a g P Q h ha hr hinc hpb
  obtain ⟨s, hs₁, hs₂, hs₃⟩ := hs V₀ l hl hal
  obtain ⟨t, ht, hT⟩ := hD V₀ s hs₁ hs₂
  refine ⟨t, ht, s, hs₁, hs₃, fun T x => ⟨(hT T x).1, fun y m hy hm => ?_⟩⟩
  have hx : Q.reduction.hom.app ((Over.forget V₀).op.obj T) (s.hom.app T x) = x :=
    congrArg (fun k => k.hom.app T x) hs₁
  have hlx : h.hom.app ((Over.forget V₀).op.obj T) (s.hom.app T x) = l.hom.app T x :=
    congrArg (fun k => k.hom.app T x) hs₃
  refine ((hT T x).2 y m (hd _ y (s.hom.app T x) m (hy.trans hx.symm) ?_)).trans
    (congrArg _ (hw _ m))
  exact (congrArg (fun z : P.extension.obj.obj ((Over.forget V₀).op.obj T) =>
    h.hom.app ((Over.forget V₀).op.obj T) y - z) hlx).trans hm

end HodgeAtoms.Stack
