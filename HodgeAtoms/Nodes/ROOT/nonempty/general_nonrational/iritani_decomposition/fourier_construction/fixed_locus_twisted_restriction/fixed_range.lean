module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus.fixed_point_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_fixed_component.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lift_torus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianTorsion.Cube.OpenSubgroup
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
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
/-- A test map fixed by a monoid action stays fixed after restriction of scalars. -/
theorem bigJFixed_fixed_restrict {Z : Scheme.{0}} {G H Q Y : Over Z} [MonObj G] [MonObj H]
    [a : ModObj G Y] (b : H ⟶ G) [IsMonHom b] (g : Q ⟶ Y)
    (h : g ∈ (fixedPointFunctor G Y).obj (op Q)) :
    letI := Mod.scalarRestriction b Y
    g ∈ (fixedPointFunctor H Y).obj (op Q) := by
  change G ◁ g ≫ a.smul = snd G Q ≫ g at h
  change H ◁ g ≫ (b ▷ Y) ≫ a.smul = snd H Q ≫ g
  rw [whisker_exchange_assoc,h,whiskerRight_snd_assoc]

/-- On a reduced test with connected complex points meeting the chosen
component, being fixed after the isogeny is equivalent to landing in that component. -/
theorem bigJFixed_fixed_range :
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
    ∀ (Q : Over S) [LocallyOfFiniteType Q.hom] [IsReduced Q.left]
      [ConnectedSpace (ComplexPoint Q)] (g : Q ⟶ Y.over) (v : ComplexPoint Q),
      Set.range (v.left ≫ g.left) ⊆ Set.range i₀.left →
      (g ∈ (fixedPointFunctor (T').X Y.over).obj (op Q) ↔ Set.range g.left ⊆ Set.range i₀.left) := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  let a := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro Q _ _ _ g v hit
  obtain ⟨_,equiv,c,hc⟩ := (isTorusFixedComponent_iff Y F₀ i₀).mp hfix
  constructor
  · let : ModObj (T').X Y.over := a
    intro fix
    have fixed (u : ComplexPoint Q) : Point.map g u ∈ MulAction.fixedPoints ℂˣ (ComplexPoint Y.over) := by
      apply bigJFixed_lift_torus Y.over b.val b.property
      intro w
      change (T').X ◁ g ≫ ModObj.smul (M := (T').X) (X := Y.over) =
        CartesianMonoidalCategory.snd (T').X Q ≫ g at fix
      have eq := congrArg (fun h => CartesianMonoidalCategory.lift w u ≫ h) fix
      simp only [CartesianMonoidalCategory.lift_whiskerLeft_assoc,
        CartesianMonoidalCategory.lift_snd_assoc] at eq
      exact eq
    let G : ComplexPoint Q → MulAction.fixedPoints ℂˣ (ComplexPoint Y.over) :=
      fun u => ⟨Point.map g u,fixed u⟩
    have cont : Continuous G := (Point.continuousMap g).continuous.subtype_mk fixed
    have eq : ConnectedComponents.mk (G v) = c := by
      apply (hc _).mpr
      have : IsReduced (Over.mk (𝟙 S)).left := inferInstanceAs (IsReduced S)
      have hk := Stacks.AlgebraicGeometry.IsClosedImmersion.ker_le_ker_of_range_subset i₀.left _ hit
      let u := IsClosedImmersion.lift i₀.left _ hk
      have hu : u ≫ i₀.left = v.left ≫ g.left := IsClosedImmersion.lift_fac _ _ hk
      have hw : u ≫ F₀.over.hom = (Over.mk (𝟙 S)).hom := by
        rw [← Over.w i₀,← Category.assoc,hu,Category.assoc,Over.w,Over.w]
      exact ⟨Over.homMk u hw,Over.OverMorphism.ext hu⟩
    let p := IsLocalRing.closedPoint ℂ
    rintro _ ⟨x,rfl⟩
    by_contra hn
    let U : Q.left.Opens := ⟨(g.left ⁻¹' Set.range i₀.left)ᶜ,
      (i₀.left.isClosedEmbedding.isClosed_range.preimage g.left.continuous).isOpen_compl⟩
    obtain ⟨w,hw⟩ := Stacks.Groupoids.exists_comp_mem_of_nonempty (k := ℂ) U ⟨x,hn⟩
    let u : ComplexPoint Q := Over.homMk w.left (by simp)
    have same : ConnectedComponents.mk (G u) = c := by
      refine Eq.trans (ConnectedComponents.coe_eq_coe'.mpr ?_) eq
      apply cont.mapsTo_connectedComponent v
      rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial
    obtain ⟨q,hq⟩ := (hc _).mp same
    apply hw
    exact ⟨q.left p,congrArg (fun z : ComplexPoint Y.over => z.left p) hq⟩
  · intro h
    clear a
    have hk := Stacks.AlgebraicGeometry.IsClosedImmersion.ker_le_ker_of_range_subset i₀.left _ h
    let u := IsClosedImmersion.lift i₀.left _ hk
    have hu : u ≫ i₀.left = g.left := IsClosedImmersion.lift_fac _ _ hk
    let j : Q ⟶ F₀.over := Over.homMk u (by rw [← Over.w i₀,← Category.assoc,hu,Over.w])
    have hf : i₀ ∈ (fixedPointFunctor (T).X Y.over).obj (op F₀.over) := equiv.smul_hom.symm
    have hf' : i₀ ∈ (fixedPointFunctor (T').X Y.over).obj (op F₀.over) := by
      change i₀ ∈ (@fixedPointFunctor _ (T').X _ Y.over (liftedTorusModObj Y.over)).obj _
      rw [liftedTorusModObj_def]
      exact bigJFixed_fixed_restrict _ i₀ hf
    have eq : j ≫ i₀ = g := Over.OverMorphism.ext hu
    rw [← eq]
    exact bigJFixed_fixed_restrict b.val.hom.hom _ ((fixedPointFunctor (T').X Y.over).map j.op hf')
end HodgeAtoms
