module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.chart_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.chart_cell

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_factN_projectiveLine
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Prestable
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.Topology.JacobsonSpace
public section

namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

open TauCeti.AlgebraicGeometry.Spaces

theorem projectiveLine_from_origin
    {K : Type} [Field K] [IsAlgClosed K] {Z : SchemePresheaf.{0}}
    (f : yoneda.obj (projectiveLine K) ⟶ Z)
    (h : ∀ (e : projectiveLine K ≅ projectiveLine K),
      e.hom ≫ (projectiveLine K ↘ Spec (.of K)) = (projectiveLine K ↘ Spec (.of K)) →
      let o := projectiveLine.polynomialPoint K (RingHom.id K) 1 0
      ∃ (W : Scheme.{0}) (w : W ⟶ projectiveLine K), Etale w ∧
        (∃ t : Spec (.of K) ⟶ W, t ≫ w = o) ∧
        yoneda.map w ≫ yoneda.map e.hom ≫ f =
          yoneda.map w ≫ yoneda.map (projectiveLine K ↘ Spec (.of K)) ≫
            yoneda.map o ≫ yoneda.map e.hom ≫ f)
    (u v : Spec (.of K) ⟶ projectiveLine K)
    (hu : u ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
    (hv : v ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _) :
    yoneda.map u ≫ f = yoneda.map v ≫ f := by
  classical
  dsimp only at h
  have chart_of_point :
      ∀ (y : Spec (.of K) ⟶ projectiveLine K),
        y ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ →
        ∃ (W : Scheme.{0}) (w : W ⟶ projectiveLine K), Etale w ∧
          (∃ t : Spec (.of K) ⟶ W, t ≫ w = y) ∧
          yoneda.map w ≫ f =
            yoneda.map w ≫ yoneda.map (projectiveLine K ↘ Spec (.of K)) ≫
              yoneda.map y ≫ f := by
    intro y hy
    obtain ⟨e, he_over, he_y⟩ := HodgeAtoms.exists_automorphism_send_to_infinity K y hy
    have he_symm_over :
        e.symm.hom ≫ (projectiveLine K ↘ Spec (.of K)) =
          (projectiveLine K ↘ Spec (.of K)) := by
      have h1 : e.inv ≫ (e.hom ≫ (projectiveLine K ↘ Spec (.of K))) =
          e.inv ≫ (projectiveLine K ↘ Spec (.of K)) := by rw [he_over]
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h1
      exact h1.symm
    obtain ⟨W, w, hwE, ⟨t, ht⟩, hweq⟩ := h e.symm he_symm_over
    have hwo : (w ≫ e.symm.hom) ≫ (projectiveLine K ↘ Spec (.of K)) =
        w ≫ (projectiveLine K ↘ Spec (.of K)) := by
      rw [Category.assoc, he_symm_over]
    have hoy : (projectiveLine.polynomialPoint K (RingHom.id K) 1 0) ≫ e.symm.hom = y := by
      rw [← he_y, Category.assoc]
      change y ≫ (e.hom ≫ e.inv) = y
      rw [Iso.hom_inv_id, Category.comp_id]
    refine ⟨W, w ≫ e.symm.hom, ?_, ⟨t, ?_⟩, ?_⟩
    · infer_instance
    · calc
        t ≫ w ≫ e.symm.hom = (t ≫ w) ≫ e.symm.hom := by rw [Category.assoc]
        _ = (projectiveLine.polynomialPoint K (RingHom.id K) 1 0) ≫ e.symm.hom := by rw [ht]
        _ = (y ≫ e.hom) ≫ e.symm.hom := by rw [he_y]
        _ = y := by
              rw [Category.assoc]
              change y ≫ (e.hom ≫ e.inv) = y
              rw [Iso.hom_inv_id, Category.comp_id]
    · have hmor :
          w ≫ (projectiveLine K ↘ Spec (.of K)) ≫
              (projectiveLine.polynomialPoint K (RingHom.id K) 1 0) ≫ e.symm.hom =
            (w ≫ e.symm.hom) ≫ (projectiveLine K ↘ Spec (.of K)) ≫ y := by
        calc
          w ≫ (projectiveLine K ↘ Spec (.of K)) ≫
                (projectiveLine.polynomialPoint K (RingHom.id K) 1 0) ≫ e.symm.hom
              = w ≫ (projectiveLine K ↘ Spec (.of K)) ≫ y := by rw [hoy]
          _ = (w ≫ e.symm.hom) ≫ (projectiveLine K ↘ Spec (.of K)) ≫ y := by
                rw [← Category.assoc (f := w ≫ e.symm.hom)
                    (g := projectiveLine K ↘ Spec (.of K)) (h := y), hwo, Category.assoc]
      have hcomp :
          yoneda.map w ≫ yoneda.map (projectiveLine K ↘ Spec (.of K)) ≫
              yoneda.map (projectiveLine.polynomialPoint K (RingHom.id K) 1 0) ≫
                yoneda.map e.symm.hom =
            yoneda.map (w ≫ e.symm.hom) ≫
              yoneda.map (projectiveLine K ↘ Spec (.of K)) ≫ yoneda.map y := by
        simp only [← yoneda.map_comp]
        rw [hmor]
      have hcompf := congrArg (fun k => k ≫ f) hcomp
      simp only [Category.assoc] at hcompf
      rw [← hcompf, ← hweq, yoneda.map_comp, Category.assoc]

  obtain ⟨W₁, w₁, hw₁E, ⟨t₁, ht₁⟩, hw₁eq⟩ := chart_of_point u hu
  obtain ⟨W₂, w₂, hw₂E, ⟨t₂, ht₂⟩, hw₂eq⟩ := chart_of_point v hv

  haveI : LocallyOfFiniteType (projectiveLine K ↘ Spec (.of K)) := by
    haveI : TauCeti.AlgebraicGeometry.PrestableFamily (projectiveLine K ↘ Spec (.of K)) :=
      inferInstance
    infer_instance
  let X : Scheme.{0} := CategoryTheory.Limits.pullback w₁ w₂
  let p₁ : X ⟶ W₁ := CategoryTheory.Limits.pullback.fst w₁ w₂
  let p₂ : X ⟶ W₂ := CategoryTheory.Limits.pullback.snd w₁ w₂
  let π : X ⟶ Spec (.of K) := p₁ ≫ w₁ ≫ (projectiveLine K ↘ Spec (.of K))
  haveI : LocallyOfFiniteType π := by
    dsimp only [π, p₁]
    infer_instance

  let U₁ : Set (projectiveLine K) := Set.range (w₁ : W₁ ⟶ projectiveLine K)
  let U₂ : Set (projectiveLine K) := Set.range (w₂ : W₂ ⟶ projectiveLine K)
  have hU₁open : IsOpen U₁ := by
    dsimp only [U₁]
    exact (w₁.isOpenMap).isOpen_range
  have hU₂open : IsOpen U₂ := by
    dsimp only [U₂]
    exact (w₂.isOpenMap).isOpen_range
  have hU₁ne : U₁.Nonempty := by
    dsimp only [U₁]
    exact ⟨w₁ (t₁ (IsLocalRing.closedPoint K)), t₁ (IsLocalRing.closedPoint K), rfl⟩
  have hU₂ne : U₂.Nonempty := by
    dsimp only [U₂]
    exact ⟨w₂ (t₂ (IsLocalRing.closedPoint K)), t₂ (IsLocalRing.closedPoint K), rfl⟩
  haveI : IrreducibleSpace (projectiveLine K) := inferInstance
  have hinter : (U₁ ∩ U₂).Nonempty := by
    have hpre : IsPreirreducible (Set.univ : Set (projectiveLine K)) :=
      PreirreducibleSpace.isPreirreducible_univ
    obtain ⟨x₁, hx₁⟩ := hU₁ne
    obtain ⟨x₂, hx₂⟩ := hU₂ne
    obtain ⟨p, -, hp⟩ :=
      hpre U₁ U₂ hU₁open hU₂open ⟨x₁, trivial, hx₁⟩ ⟨x₂, trivial, hx₂⟩
    exact ⟨p, hp.1, hp.2⟩

  obtain ⟨p, hp₁, hp₂⟩ := hinter
  obtain ⟨x₁, hx₁⟩ := hp₁
  obtain ⟨x₂, hx₂⟩ := hp₂
  have hx : w₁ x₁ = w₂ x₂ := hx₁.trans hx₂.symm
  obtain ⟨z, hz₁, hz₂⟩ :=
    AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := w₁) (g := w₂) x₁ x₂ hx

  haveI : Subsingleton (Spec (.of K)) := inferInstance
  haveI : JacobsonSpace (Spec (.of K)) := by
    rw [jacobsonSpace_iff_locallyClosed]
    intro Z hZ hZlc
    obtain ⟨x, hxZ⟩ := hZ
    have hxclosed : x ∈ closedPoints (Spec (.of K)) := by
      rw [mem_closedPoints_iff]
      have hsing : ({x} : Set (Spec (.of K))) = Set.univ := by
        ext y
        exact ⟨fun _ => trivial, fun _ => Subsingleton.elim y x⟩
      rw [hsing]
      exact isClosed_univ
    exact ⟨x, hxZ, hxclosed⟩
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace π
  have hXne : (Set.univ : Set X).Nonempty := ⟨z, trivial⟩
  obtain ⟨y, -, hyclosed⟩ :=
    nonempty_inter_closedPoints (X := X) (Z := Set.univ) hXne isClosed_univ.isLocallyClosed

  have hcy := mem_closedPoints_iff.mp hyclosed
  let c : Spec (.of K) ⟶ X := pointOfClosedPoint π y hcy
  have hcπ : c ≫ π = 𝟙 _ := pointOfClosedPoint_comp π y hcy
  let a : Spec (.of K) ⟶ W₁ := c ≫ p₁
  let b : Spec (.of K) ⟶ W₂ := c ≫ p₂
  have hab : a ≫ w₁ = b ≫ w₂ := by
    dsimp only [a, b, c, p₁, p₂]
    simp only [Category.assoc, CategoryTheory.Limits.pullback.condition]
  have haO : a ≫ w₁ ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ := by
    have hc := hcπ
    dsimp only [a, c, p₁, π] at hc ⊢
    simpa only [Category.assoc] using hc
  have hbO : b ≫ w₂ ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ := by
    rw [← Category.assoc, ← hab, Category.assoc]
    exact haO
  have hprefix₁ :
      yoneda.map a ≫ yoneda.map w₁ ≫
          yoneda.map (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ := by
    rw [← yoneda.map_comp, ← yoneda.map_comp, haO, yoneda.map_id]
  have hprefix₂ :
      yoneda.map b ≫ yoneda.map w₂ ≫
          yoneda.map (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ := by
    rw [← yoneda.map_comp, ← yoneda.map_comp, hbO, yoneda.map_id]
  have hchart_u : yoneda.map (a ≫ w₁) ≫ f = yoneda.map u ≫ f := by
    have h := congrArg (fun k => yoneda.map a ≫ k) hw₁eq
    calc
      yoneda.map (a ≫ w₁) ≫ f
          = yoneda.map a ≫ (yoneda.map w₁ ≫ f) := by
              rw [yoneda.map_comp, Category.assoc]
      _ = yoneda.map a ≫
            (yoneda.map w₁ ≫ yoneda.map (projectiveLine K ↘ Spec (.of K)) ≫
              yoneda.map u ≫ f) := h
      _ = (yoneda.map a ≫
            (yoneda.map w₁ ≫ yoneda.map (projectiveLine K ↘ Spec (.of K)))) ≫
            yoneda.map u ≫ f := by
              simp only [Category.assoc]
      _ = yoneda.map u ≫ f := by
              rw [hprefix₁, Category.id_comp]
  have hchart_v : yoneda.map (b ≫ w₂) ≫ f = yoneda.map v ≫ f := by
    have h := congrArg (fun k => yoneda.map b ≫ k) hw₂eq
    calc
      yoneda.map (b ≫ w₂) ≫ f
          = yoneda.map b ≫ (yoneda.map w₂ ≫ f) := by
              rw [yoneda.map_comp, Category.assoc]
      _ = yoneda.map b ≫
            (yoneda.map w₂ ≫ yoneda.map (projectiveLine K ↘ Spec (.of K)) ≫
              yoneda.map v ≫ f) := h
      _ = (yoneda.map b ≫
            (yoneda.map w₂ ≫ yoneda.map (projectiveLine K ↘ Spec (.of K)))) ≫
            yoneda.map v ≫ f := by
              simp only [Category.assoc]
      _ = yoneda.map v ≫ f := by
              rw [hprefix₂, Category.id_comp]
  rw [← hchart_u, ← hchart_v, hab]

end HodgeAtoms.Stack
