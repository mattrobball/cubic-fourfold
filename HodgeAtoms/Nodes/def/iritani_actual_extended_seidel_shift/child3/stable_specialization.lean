module

public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act_api2.api
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.postcomp_iff

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory
namespace HodgeAtoms
open Stack

/-- Equivariance up to reparametrization specializes to fixedness. -/
theorem seidelStableSpecialization {S Y : Scheme.{0}} {sY : Y ⟶ S}
    [AlgebraicGeometry.IsIntegral Y] [Smooth sY] [IsGrothendieckProjective sY]
    {G : (Over S)ᵒᵖ ⥤ GrpCat.{0}} (A : TargetPresheafAction sY G) (n : ℕ)
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    (sR : Spec (CommRingCat.of R) ⟶ S) :
    let B := Over.mk sR
    let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let D := Over.mk (j ≫ sR)
    let i : D ⟶ B := Over.homMk j rfl
    ∀ {U : Over S} (s : U ⟶ B) (r : B ⟶ B) (a : D ⟶ D),
      s ≫ r = s → i ≫ r = a ≫ i →
      ∀ (g : G.obj (op B)) (η : MarkedMapObject sY sR n), η.of.obj.IsStableMap →
      Nonempty ((markedMapPostcompAct A n D (G.map i.op g)).obj
          ((markedMapPull sY n i).obj η) ≅
        (markedMapPull sY n a).obj ((markedMapPull sY n i).obj η)) →
      Nonempty ((markedMapPostcompAct A n U (G.map s.op g)).obj
        ((markedMapPull sY n s).obj η) ≅ (markedMapPull sY n s).obj η) := by
  intro B j D i U s r a hsr hir g η hs he
  obtain ⟨e⟩ := he
  let F := stableMapSlicePseudofunctor sY n
  let η' := (F.map r.op.toLoc).toFunctor.obj ⟨η, hs⟩
  let ξ := (markedMapPostcompAct A n B g).obj η
  have hx : ξ.of.obj.IsStableMap :=
    (isStableMap_postcomp_iff η.of.obj (A.act B g).hom (A.act_snd B g)).2 hs
  have eg : (markedMapPull sY n i).obj ξ ≅
      (markedMapPull sY n i).obj η'.obj := by
    refine (eqToIso (markedMapPostcompAct_pullback A n i g)).app η ≪≫ e ≪≫
      ((markedMapPullComp sY n i a).app η).symm ≪≫ ?_ ≪≫
      (markedMapPullComp sY n r i).app η
    exact eqToIso (by rw [hir])
  obtain ⟨φ, _, _⟩ := (stableMap_valuative_uniqueness sY n R K sR).1
    ⟨ξ, hx⟩ η' eg
  have eb : ξ ≅ η'.obj := (ObjectProperty.ι _).mapIso φ
  refine ⟨((eqToIso (markedMapPostcompAct_pullback A n s g)).app η).symm ≪≫
    (markedMapPull sY n s).mapIso eb ≪≫
    ((markedMapPullComp sY n r s).app η).symm ≪≫ ?_⟩
  exact eqToIso (by rw [hsr])
end HodgeAtoms
