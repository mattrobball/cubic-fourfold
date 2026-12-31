module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_neighbourhood
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.connected_factor
import TauCeti.AlgebraicGeometry.Noetherian
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen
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

/-- A torus-fixed map from a preconnected test scheme meeting the chosen
component factors through it scheme-theoretically, even on nilpotents. -/
theorem bigJFixed_fixed_factor :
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
    ∀ (U : Over S) [PreconnectedSpace U.left] (f : U ⟶ Y.over),
      f ∈ (fixedPointFunctor (T').X Y.over).obj (op U) →
      (f.left ⁻¹' Set.range i₀.left).Nonempty →
      ∃ t : U ⟶ F₀.over, t ≫ i₀ = f := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  have range := bigJFixed_fixed_range Y F₀ i₀ hfix b
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro U _ f hf hit
  have : IsNoetherian Y.over.left := isNoetherian_of_finiteType Y.over.hom
  suffices ∃ t : U.left ⟶ F₀.over.left, t ≫ i₀.left = f.left by
    obtain ⟨t,ht⟩ := this
    exact ⟨Over.homMk t (by rw [← Over.w i₀,← Category.assoc,ht,Over.w]),
      Over.OverMorphism.ext ht⟩
  apply bigJFixed_connected_factor i₀.left f.left hit
  intro x hx
  obtain ⟨V,u,hu,⟨y,hy⟩,Z,j,sm,con,fix,t,ht⟩ :=
    bigJFixed_fixed_neighbourhood Y.over U f hf x
  refine ⟨V,u,hu,⟨y,hy⟩,?_⟩
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  have : IsIntegral Z.left := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth Z.hom
  have : ConnectedSpace (ComplexPoint Z) := ComplexPoint.connectedSpace Z
  obtain ⟨z,hz⟩ := hx
  have eq : j.left (t y) = i₀.left z := by
    rw [← Scheme.Hom.comp_apply,ht,Scheme.Hom.comp_apply,hy,hz]
  obtain ⟨w,_,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := j.left) (g := i₀.left) _ _ eq
  let B := Over.mk (pullback.fst j.left i₀.left ≫ Z.hom)
  have : LocallyOfFiniteType B.hom := by
    change LocallyOfFiniteType (pullback.fst j.left i₀.left ≫ Z.hom)
    infer_instance
  obtain ⟨a,_⟩ := Stacks.Groupoids.exists_comp_mem_of_nonempty (k := ℂ) (A := B) ⊤ ⟨w,trivial⟩
  let v : ComplexPoint Z := Over.homMk (a.left ≫ pullback.fst j.left i₀.left)
    (by rw [Category.assoc]; exact a.w)
  have mem : Set.range (v.left ≫ j.left) ⊆ Set.range i₀.left := by
    change Set.range ((a.left ≫ pullback.fst j.left i₀.left) ≫ j.left) ⊆ _
    rw [Category.assoc,pullback.condition]
    rintro _ ⟨q,rfl⟩
    exact ⟨_,rfl⟩
  have incl := (range Z j v mem).mp fix
  have ker := Stacks.AlgebraicGeometry.IsClosedImmersion.ker_le_ker_of_range_subset i₀.left j.left incl
  refine ⟨t ≫ IsClosedImmersion.lift i₀.left j.left ker,?_⟩
  rw [Category.assoc,IsClosedImmersion.lift_fac,ht]
end HodgeAtoms
