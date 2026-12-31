module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.near_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.contact_stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option backward.isDefEq.respectTransparency false
open Stack
/-- At a nonisolated marking over the chosen fixed component, the pulled-back fixed ideal has zero stalk. -/
theorem bigJFixed_nonisolated_stalk :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F₀ : SmoothProjectiveComplexVariety) (i₀ : F₀.over ⟶ Y.over) [IsClosedImmersion i₀.left],
        IsTorusFixedComponent Y F₀ i₀ →
    ∀ b : {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    ∀ (n : ℕ) (ξ : MarkedMapObject Y.over.hom (𝟙 S) n) (j : Fin n),
    let f := ξ.of.obj.map ≫ pullback.fst Y.over.hom (𝟙 S)
    let x := ξ.of.obj.curve.marking j (IsLocalRing.closedPoint ℂ)
    f x ∈ Set.range i₀.left → connectedComponentIn (f ⁻¹' Set.range i₀.left) x ≠ {x} →
    ∃ D : Y.over.left.IdealSheafData,
      Over.homMk D.subschemeι rfl ∈ (fixedPointFunctor (T').X Y.over).obj
        (op (Over.mk (D.subschemeι ≫ Y.over.hom))) ∧ (D.comap f).stalkIdeal x = ⊥ := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  intro n ξ j f x hx hne
  let D := i₀.left.ker
  refine ⟨D, ?_, ?_⟩
  · obtain ⟨_,equiv,_⟩ := (isTorusFixedComponent_iff Y F₀ i₀).mp hfix
    let Q := Over.mk (D.subschemeι ≫ Y.over.hom)
    let g : Q ⟶ Y.over := Over.homMk D.subschemeι rfl
    have hk : i₀.left.ker ≤ D.subschemeι.ker := by rw [D.ker_subschemeι]
    let u := IsClosedImmersion.lift i₀.left _ hk
    have hu : u ≫ i₀.left = g.left := IsClosedImmersion.lift_fac _ _ hk
    let j : Q ⟶ F₀.over := Over.homMk u (by rw [← Over.w i₀,← Category.assoc,hu,Over.w])
    have hf : i₀ ∈ (fixedPointFunctor (T).X Y.over).obj (op F₀.over) := equiv.smul_hom.symm
    have hf' : i₀ ∈ (fixedPointFunctor (T').X Y.over).obj (op F₀.over) := by
      change i₀ ∈ (@fixedPointFunctor _ (T').X _ Y.over (liftedTorusModObj Y.over)).obj _
      rw [liftedTorusModObj_def]
      exact bigJFixed_fixed_restrict _ i₀ hf
    have eq : j ≫ i₀ = g := Over.OverMorphism.ext hu
    change g ∈ _
    rw [← eq]
    exact bigJFixed_fixed_restrict b.val.hom.hom _ ((fixedPointFunctor (T').X Y.over).map j.op hf')
  · apply bigJFixed_contact_stalk ξ.of.obj.curve j
    have hs : (D.support : Set Y.over.left) = Set.range i₀.left := by
      unfold D
      rw [Scheme.Hom.support_ker, i₀.left.isClosedEmbedding.isClosed_range.closure_eq]
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap]
    change ∃ y ∈ connectedComponentIn (f ⁻¹' (D.support : Set Y.over.left)) x, y ≠ x
    rw [hs]
    by_contra! h
    exact hne (Set.Subset.antisymm (fun y hy => h y hy)
      (Set.singleton_subset_iff.mpr (mem_connectedComponentIn hx)))

end HodgeAtoms
