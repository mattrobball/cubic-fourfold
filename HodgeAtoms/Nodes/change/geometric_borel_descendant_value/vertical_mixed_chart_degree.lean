module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_chart_degree
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.chart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci_partition
import HodgeAtoms.Nodes.def.stack_layer.stable_map_object_property.api

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A map of curves preserving the maps to the targets through a
correspondence over a common base respects the structure morphisms. -/
theorem markedMapBaseOfTarget {D U W V X Y : Scheme.{0}} {n : ℕ} (i : Fin n)
    {b : X ⟶ D} {c : Y ⟶ D} {r : W ⟶ D} {t : V ⟶ D}
    (x : MarkedMapObject b r n) (y : MarkedMapObject c t n)
    (m : V ⟶ W) (l : y.of.obj.curve.total ⟶ x.of.obj.curve.total)
    (hl : l ≫ x.of.obj.curve.toBase = y.of.obj.curve.toBase ≫ m)
    (j : x.of.obj.curve.total ⟶ U) (p : U ⟶ X) (q : U ⟶ Y) (hq : q ≫ c = p ≫ b)
    (hx : j ≫ p = x.of.obj.map ≫ pullback.fst _ _)
    (hy : y.of.obj.map ≫ pullback.fst _ _ = l ≫ j ≫ q) : m ≫ r = t := by
  have hh := congrArg (fun a => y.of.obj.curve.marking i ≫ a ≫ c) hy
  rw [Category.assoc,pullback.condition,← Category.assoc y.of.obj.map,y.of.obj.w,
      Category.assoc l,Category.assoc j,hq,← Category.assoc j,hx,Category.assoc,
      pullback.condition,← Category.assoc x.of.obj.map,x.of.obj.w,← Category.assoc l,hl] at hh
  simpa only [← Category.assoc, y.of.obj.curve.marking_comp_toBase, Category.id_comp] using hh.symm

/-- The degree of an ordinary stable family identified with the natural
mixed map on a connected principal chart is the fibre pushforward. -/
theorem verticalMixedChartDegree (W : SmoothProjectiveComplexVariety)
    [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)] (hT : IsSplitTorusOver T)
    {s : ℕ} {r l : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 r l)
    {Y : Over a.pair.quotient.left}
    {cover : a.pair.torsorObject.E ⊗ W.over ⟶ (Over.map a.pair.quotient.hom).obj Y}
    {coordinates : ComplexPoint a.pair.torsorObject.E ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ))}
    {eB : ComplexPoint a.pair.quotient ≃ₜ borelApproximation PUnit.{1} s}
    {eY : ComplexPoint ((Over.map a.pair.quotient.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint W.over) s}
    (h : BorelAssociatedBundleChart s a.pair.torsorObject.E W.over a.pair.quotient Y
      a.pair.torsorObject.π cover coordinates eB eY)
    [IsIntegral Y.left] [IsProjective (Y.hom ≫ a.pair.quotient.hom)]
    [Smooth (Y.hom ≫ a.pair.quotient.hom)] (v : ComplexPoint a.pair.torsorObject.E)
    (n : ℕ) (i : Fin n) :
    let B := a.pair.quotient
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Y.left, structureMap := Y.hom ≫ B.hom, smooth := inferInstance }
    let t : W.over ⟶ a.pair.torsorObject.E := Over.homMk (W.over.hom ≫ v.left)
      (by rw [Category.assoc,v.w]; exact Category.comp_id _)
    let f : W.over ⟶ V.over := lift t (𝟙 W.over) ≫ cover
    ∀ b : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint W.over),
      let M := stableMapEquivariantChowStack W T hT n b (𝟙 T)
      let q := stackActionQuotientForget T M.stack M.action
      ∀ (Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n)),
        IsNaturalMixedStableMap W T hT (𝟙 T) n b a Y cover Φ →
        ∀ (A : Scheme.{0}) (y : (a.mixed q).X.toSchPseudofunctor.obj ⟨op A⟩)
          (u : A ⟶ a.pair.torsorObject.E.left), y.snd.down.as = u ≫ a.pair.torsorObject.π.left →
          let z := (Φ.app ⟨op A⟩).toFunctor.obj y
          ∀ (R : Over S) [ConnectedSpace R.left] (_ : ComplexPoint R)
            (ζ : MarkedMapObject V.structureMap R.hom n), ζ.of.obj.IsStableMap →
            ∀ (e : ζ.of.obj.curve.total ≅ z.val.fiber.obj.of.obj.curve.total)
              (g : R.left ≅ z.val.base.left),
              e.hom ≫ z.val.fiber.obj.of.obj.curve.toBase = ζ.of.obj.curve.toBase ≫ g.hom →
              ζ.of.obj.map ≫ pullback.fst V.structureMap R.hom =
                e.hom ≫ z.val.fiber.obj.of.obj.map ≫ pullback.fst Y.hom z.val.base.hom →
              (degreeStableMapProperty V n
                (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) b)).prop ⟨op R⟩ ζ := by
  intro B V t f b M q Φ hΦ A y u hy z R hR p ζ hs e g hg he
  let := stableMapObjectProperty_isClosed W.structureMap n
  let U := a.pair.torsorObject.E
  obtain ⟨x,hx,hb,k,hk,_,j,ju,jx,jy⟩ := naturalMixedStableMap_chart W T n b hT (𝟙 T) a Y cover Φ hΦ A y u hy
  have hu : x.base.hom = eqToHom hx ≫ u ≫ U.hom := by
    have hh := congrArg (fun m => (x.fiber.obj.of.obj.curve.marking i ≫ j) ≫ m)
      ((Over.w (snd U W.over)).trans (Over.w (fst U W.over)).symm)
    dsimp only at hh
    erw [Category.assoc, Category.assoc, ← Category.assoc j, jx, Category.assoc,
      pullback.condition, ← Category.assoc x.fiber.obj.of.obj.map, x.fiber.obj.of.obj.w,
      ← Category.assoc j, ju] at hh
    simpa only [← Category.assoc, x.fiber.obj.of.obj.curve.marking_comp_toBase,
      Category.id_comp] using hh
  let m := g ≪≫ eqToIso (z.property.trans hx.symm)
  have hm : (e ≪≫ k).hom ≫ x.fiber.obj.of.obj.curve.toBase =
      ζ.of.obj.curve.toBase ≫ m.hom := by
    rw [Iso.trans_hom,Category.assoc,hk,← Category.assoc,hg,Category.assoc]
    rfl
  have hl : ζ.of.obj.map ≫ pullback.fst V.structureMap R.hom = (e ≪≫ k).hom ≫ j ≫ cover.left := by
    erw [he,jy,Iso.trans_hom,Category.assoc]
  have hw : m.hom ≫ x.base.hom = R.hom :=
    markedMapBaseOfTarget i x.fiber.obj ζ m.hom (e ≪≫ k).hom hm j (snd U W.over).left
      cover.left (cover.w.trans (Over.w (snd U W.over)).symm) jx hl
  let w : R ≅ x.base := Over.isoMk m hw
  let u' : x.base ⟶ U := Over.homMk (eqToHom hx ≫ u) (by rw [Category.assoc]; exact hu.symm)
  obtain ⟨hd,_,hc⟩ := homdeg_base_loci_partition V n R ζ
  let D := markedMapDescendedDegreeOpen V.structureMap n R ζ
  obtain ⟨a₀⟩ := (inferInstance : Nonempty R.left)
  have hv : a₀ ∈ ⋃ d, (D d : Set R.left) := by rw [show (⋃ d, (D d : Set R.left)) = _ from hc]; trivial
  obtain ⟨d,hv⟩ := Set.mem_iUnion.mp hv
  have hcl : IsClopen (D d : Set R.left) := by
    have : IsClosedImmersion (D d).ι := (hd d).2.1
    refine ⟨?_,(D d).isOpen⟩
    rw [← Scheme.Opens.range_ι]
    exact (D d).ι.isClosedEmbedding.isClosed_range
  have hz : (degreeStableMapProperty V n d).prop ⟨op R⟩ ζ :=
    degreeStableMapProperty_intro (show D d = ⊤ from SetLike.coe_injective (hcl.eq_univ ⟨a₀,hv⟩))
      (stableMapObjectProperty_prop_iff.mpr hs)
  have hd' := verticalChartDegree W h v w p u' n x.fiber.obj ζ (e ≪≫ k) hm j ju jx hl b d hb hz
  exact hd' ▸ hz

end HodgeAtoms
