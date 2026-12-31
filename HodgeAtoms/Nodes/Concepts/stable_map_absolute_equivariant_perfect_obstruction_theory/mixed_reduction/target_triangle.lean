module
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.restricted_marking.square
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.coefficient_triangle
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b


/-- Restrict a marking to the target diagram and transport the coefficient.
The two target fibres are thin, so their three coherence diagrams commute. -/
theorem markedTargetCoefficientTriangle {R P Y R' P' Y' Z X W W' : StackInGroupoids.{u}}
    {q : StackInGroupoids.Hom P Y} {p : StackInGroupoids.Hom P X}
    {q' : StackInGroupoids.Hom P' Y'} {p' : StackInGroupoids.Hom P' Z}
    {a b : StackInGroupoids.Hom R P} {a' b' : StackInGroupoids.Hom R' P'}
    {t : StackInGroupoids.Hom R W} {t' : StackInGroupoids.Hom R' W'} {r : StackInGroupoids.Hom R' R}
    {κ : StackInGroupoids.Hom P' P} {ν : StackInGroupoids.Hom Y' Y}
    {i : StackInGroupoids.Hom Z X} {h : StackInGroupoids.Hom W' W}
    {s act : StackInGroupoids.Hom W X} {s' act' : StackInGroupoids.Hom W' Z}
    (c : Cell(R, Y; a.vcomp q, b.vcomp q)) (c' : Cell(R', Y'; a'.vcomp q', b'.vcomp q'))
    (cq : Cell(P', Y; q'.vcomp ν, κ.vcomp q)) (cp : Cell(P', X; κ.vcomp p, p'.vcomp i))
    (d₁ : Cell(R', P; a'.vcomp κ, r.vcomp a)) (d₂ : Cell(R', P; b'.vcomp κ, r.vcomp b))
    (τ : Cell(R', W; t'.vcomp h, r.vcomp t))
    (β₁ : Cell(W', X; s'.vcomp i, h.vcomp s)) (β₂ : Cell(W', X; act'.vcomp i, h.vcomp act))
    (before : Cell(R, X; a.vcomp p, t.vcomp s)) (after : Cell(R, X; b.vcomp p, t.vcomp act))
    (before' : Cell(R', Z; a'.vcomp p', t'.vcomp s')) (after' : Cell(R', Z; b'.vcomp p', t'.vcomp act'))
    (thinY : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : Y.toSchPseudofunctor.obj T}
      (f g : x ⟶ y), f = g)
    (thinX : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : X.toSchPseudofunctor.obj T}
      (f g : x ⟶ y), f = g)
    (hR : IsDeligneMumford R) (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y)
    (hR' : IsDeligneMumford R') (hP' : IsDeligneMumford P') (hY' : IsDeligneMumford Y')
    (hZ : IsDeligneMumford Z) (hX : IsDeligneMumford X) (hW : IsDeligneMumford W) (hW' : IsDeligneMumford W')
    {E : DerivedCategory (DifferentialStackModules Y)} {K : DerivedCategory (DifferentialStackModules X)}
    {E' : DerivedCategory (DifferentialStackModules Y')}
    (j : (dmStackDerivedPullback q hY hP).obj E ≅ (dmStackDerivedPullback p hX hP).obj K)
    (ε : E' ≅ (dmStackDerivedPullback ν hY hY').obj E)
    (δ : (dmStackDerivedPullback s hX hW).obj K ≅ (dmStackDerivedPullback act hX hW).obj K)
    (mark : ((dmStackDerivedPullback a hP hR).mapIso j ≪≫
          (dmDerivedPullbackSquareOfTwoCell p a s t before hX hP hW hR).app K).hom ≫
        (dmStackDerivedPullback t hW hR).map δ.hom =
      (dmDerivedPullbackSquareOfTwoCell q a q b c hY hP hP hR).hom.app E ≫
        ((dmStackDerivedPullback b hP hR).mapIso j ≪≫
          (dmDerivedPullbackSquareOfTwoCell p b act t after hX hP hW hR).app K).hom)
    {V : DerivedCategory (DifferentialStackModules Z)}
    (i₀ : (dmStackDerivedPullback i hX hZ).obj K ≅ V)
    (δ' : (dmStackDerivedPullback s' hZ hW').obj V ≅ (dmStackDerivedPullback act' hZ hW').obj V)
    (hδ : (dmStackDerivedPullback s' hZ hW').map i₀.hom ≫ δ'.hom =
      (fixedObstructionDescentIso i h s act s' act' β₁ β₂ hX hZ hW hW' K δ).hom ≫
        (dmStackDerivedPullback act' hZ hW').map i₀.hom) :
    let j₀ := (dmStackDerivedPullback q' hY' hP').mapIso ε ≪≫
      (dmDerivedPullbackSquareOfTwoCell ν q' q κ cq hY hY' hP hP').app E ≪≫
      (dmStackDerivedPullback κ hP hP').mapIso j ≪≫
      (dmDerivedPullbackSquareOfTwoCell p κ i p' cp hX hP hZ hP').app K
    let j' := j₀ ≪≫ (dmStackDerivedPullback p' hZ hP').mapIso i₀
    let l₀ := dmEtaleDerivedTriangleComparison q' a' (b'.vcomp q') c' hP' hY' hR'
    let l₁ := dmEtaleDerivedTriangleComparison q' b' (b'.vcomp q') (Iso.refl _) hP' hY' hR'
    let r₀ := dmEtaleDerivedTriangleComparison p' a' (t'.vcomp s') before' hP' hZ hR'
    let r₁ := dmEtaleDerivedTriangleComparison p' b' (t'.vcomp act') after' hP' hZ hR'
    let s₀ := dmEtaleDerivedTriangleComparison s' t' (t'.vcomp s') (Iso.refl _) hW' hZ hR'
    let s₁ := dmEtaleDerivedTriangleComparison act' t' (t'.vcomp act') (Iso.refl _) hW' hZ hR'
    (l₀.inv.app E' ≫ (dmStackDerivedPullback a' hP' hR').map j'.hom ≫ r₀.hom.app V) ≫
      (s₀.inv.app V ≫ (dmStackDerivedPullback t' hW' hR').map δ'.hom ≫ s₁.hom.app V) =
      l₁.inv.app E' ≫ (dmStackDerivedPullback b' hP' hR').map j'.hom ≫ r₁.hom.app V := by
  intro j₀ j' l₀ l₁ r₀ r₁ s₀ s₁
  refine markedCoefficientTriangle q' p' a' b' t' s' act' c' before' after' hP' hY' hZ hR' hW'
    j₀ i₀ (fixedObstructionDescentIso i h s act s' act' β₁ β₂ hX hZ hW hW' K δ) δ' ?_ hδ
  refine restrictedMarking_square c c' cq cp d₁ d₂ τ β₁ β₂ before after before' after' ?_ ?_ ?_
    hR hP hY hR' hP' hY' hZ hX hW hW' j ε δ mark
  all_goals
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext
    ext x
    first | exact thinY T _ _ | exact thinX T _ _

end HodgeAtoms
