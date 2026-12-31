module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.iff.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "D(" Y "," n "," β ")" => (degreeStableMapProperty Y n β).fullsubcategory

variable {Y A : SmoothProjectiveComplexVariety} {β : H₂(Y)} {δ : H₂(A)}
  {n : ℕ} {j : Y.over ⟶ A.over}

/-- A morphism over the complex point takes a slice family to a family over the same slice scheme. -/
theorem qrrSliceOutput {k : ℕ} (p : StackOver.Hom M(Y,n,β) M(A,k,δ)) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed A k δ
    ∀ T : Over B₀, ∀ ξ : D(Y,n,β).obj ⟨op T⟩,
      ∃ ζ : D(A,k,δ).obj ⟨op T⟩, (p.left.app ⟨op T.left⟩).toFunctor.obj
        (SliceExtension.mk (F := D(Y,n,β)) T.hom ξ) = SliceExtension.mk (F := D(A,k,δ)) T.hom ζ := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed A k δ
  intro T ξ
  let x := SliceExtension.mk (F := D(Y,n,β)) T.hom ξ
  let y := (p.left.app ⟨op T.left⟩).toFunctor.obj x
  have h : M(A,k,δ).str y = T.hom := StackOver.Hom.str_app p _ x
  obtain ⟨s,ζ,he⟩ := exists_inclFibre_obj_eq (F := D(A,k,δ)) y
  have hs : s = T.hom := (congrArg (fun u => M(A,k,δ).str u) he).trans h
  subst s
  exact ⟨ζ,he.symm⟩

/-- A marked curve comparison preserving values in the ambient variety gives an isomorphism of prestable maps to the pulled back target. -/
theorem qrrPostcompCurveIso (j : Y.over ⟶ A.over) [AlgebraicGeometry.IsClosedImmersion j.left] (T : Over B₀)
    (P : PrestableMap (pullback.snd Y.structureMap T.hom) n)
    (R : PrestableMap (pullback.snd A.structureMap T.hom) n)
    (c : P.curve.total ≅ R.curve.total)
    (b : c.hom ≫ R.curve.toBase = P.curve.toBase)
    (m : ∀ i, P.curve.marking i ≫ c.hom = R.curve.marking i)
    (v : c.hom ≫ R.map ≫ pullback.fst A.structureMap T.hom =
      P.map ≫ pullback.fst Y.structureMap T.hom ≫ j.left) :
    Nonempty (R ≅ P.postcomp (qrrPostcompTarget Y A j T) (qrrPostcompTarget_snd Y A j T)) := by
  refine ⟨(PrestableMap.isoMk (PointedPrestableFamily.isoMk c b m) ?_).symm⟩
  rw [PointedPrestableFamily.isoMk_hom_hom, PrestableMap.postcomp_map]
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, qrrPostcompTarget_fst, v]
  · rw [Category.assoc, Category.assoc, qrrPostcompTarget_snd, R.w, P.w, b]

/-- A stable-map morphism preserving the curve and postcomposing the map to the target acts on each slice by postcomposition up to isomorphism. -/
theorem qrrSlicePostcomp [AlgebraicGeometry.IsClosedImmersion j.left] {p : StackOver.Hom M(Y,n,β) M(A,n,δ)} (hp : QrrFlowGRRPostcomp j p) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed A n δ
    ∀ T : Over B₀, ∀ ξ : D(Y,n,β).obj ⟨op T⟩,
      ∃ ζ : D(A,n,δ).obj ⟨op T⟩, (p.left.app ⟨op T.left⟩).toFunctor.obj
        (SliceExtension.mk (F := D(Y,n,β)) T.hom ξ) = SliceExtension.mk (F := D(A,n,δ)) T.hom ζ ∧
        Nonempty (ζ.obj.of.obj ≅ ξ.obj.of.obj.postcomp (qrrPostcompTarget Y A j T)
          (qrrPostcompTarget_snd Y A j T)) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed A n δ
  intro T ξ
  obtain ⟨ζ,e⟩ := qrrSliceOutput p T ξ
  refine ⟨ζ,e,?_⟩
  let x := SliceExtension.mk (F := D(Y,n,β)) T.hom ξ
  let z : M(Y,n,β).X.toSchPseudofunctor.CoGrothendieck := ⟨T.left,x⟩
  obtain ⟨c,b,hb,hd,hm,hv,_⟩ := (qrrFlowGRRPostcomp_iff j p).mp hp
  let P := ξ.obj.of.obj
  let R (y : M(A,n,δ).X.toSchPseudofunctor.obj ⟨op T.left⟩) :=
    (stableMapFamily A n δ).obj ⟨T.left,y⟩
  have aux : ∃ a : P.curve.total ≅ (R ((p.left.app ⟨op T.left⟩).toFunctor.obj x)).fiber.of.obj.curve.total,
      let L := R ((p.left.app ⟨op T.left⟩).toFunctor.obj x)
      ∃ h : T.left = L.base.left,
        a.hom ≫ L.fiber.of.obj.curve.toBase = P.curve.toBase ≫ eqToHom h ∧
        (∀ i, P.curve.marking i ≫ a.hom = eqToHom h ≫ L.fiber.of.obj.curve.marking i) ∧
        a.hom ≫ L.fiber.of.obj.map ≫ pullback.fst A.structureMap L.base.hom =
          P.map ≫ pullback.fst Y.structureMap T.hom ≫ j.left := by
    obtain ⟨h,hb'⟩ := hb z
    refine ⟨c z,h,?_,?_,hv z⟩
    · exact (hd z).trans (congrArg (P.curve.toBase ≫ ·) hb')
    · intro i
      exact (hm z i).trans (congrArg (· ≫ _) hb')
  dsimp only [x] at aux
  rw [e] at aux
  obtain ⟨a,h,d,m,v⟩ := aux
  have k : eqToHom h = 𝟙 T.left := rfl
  refine qrrPostcompCurveIso j T P ζ.obj.of.obj a ?_ ?_ v
  · exact d.trans ((congrArg (P.curve.toBase ≫ ·) k).trans (Category.comp_id _))
  · intro i
    exact (m i).trans ((congrArg (· ≫ _) k).trans (Category.id_comp _))

end HodgeAtoms
