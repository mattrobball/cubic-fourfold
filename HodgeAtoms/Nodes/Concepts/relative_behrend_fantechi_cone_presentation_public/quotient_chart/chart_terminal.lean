module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivial_torsor_chart_data
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.chart_points
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.section_total
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.trivialized_hom

/-! # Local sections and fibres of the trivial-torsor chart of `[B/A]` -/

public section

universe w v u

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option hygiene false in
local notation "SectionsOf(" B ")" =>
  ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).comp
    (catObjectULift.{max u v})).comp (catULift.{max u v})

/-- An object of `[B/A]` over `x₀` whose torsor has a section over `x₀` is the image of a section
of `B` under the trivial-torsor chart. -/
theorem exists_chart_iso_of_torsor_section {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)
    (χ : SectionsOf(B) ⟶ abelianQuotientStack J A B d) (T : TrivialTorsorChartData J A B d χ)
    (x₀ : C) (P : sliceQuotientObjects J A B d x₀)
    (p : P.torsor.sheaf.obj.obj (op (Over.mk (𝟙 x₀)))) :
    ∃ b : SectionsOf(B).obj ⟨op x₀⟩, Nonempty
      ((show sliceQuotientObjects J A B d x₀ from (χ.app ⟨op x₀⟩).toFunctor.obj b) ≅ P) := by
  let b : SectionsOf(B).obj ⟨op x₀⟩ := ULift.up (ULift.up (Discrete.mk (P.toB _ p)))
  obtain ⟨f, -⟩ := existsUnique_hom_of_trivialization J A B d x₀ _ P _
    (T.trivialization x₀ b) p rfl
  exact ⟨b, ⟨(Groupoid.isoEquivHom _ _).symm f⟩⟩

/-- Let `τ` be a section of `B` over `x₀`, let `g' : x' ⟶ x₀` be a map and `a'` a section of `A`
over `x'`, such that every pair of a map `g : x ⟶ x₀` and a section of `A` over `x` comes from
`(g', a')` by a unique map `x ⟶ x'`. Then there is a section of `B` over `x'` and a map over `g'`
from its trivial torsor to that of `τ` through which every map from a trivial torsor to that of
`τ` factors by a unique map of sections. -/
theorem exists_chart_terminal {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)
    (χ : SectionsOf(B) ⟶ abelianQuotientStack J A B d) (T : TrivialTorsorChartData J A B d χ)
    (τ : Pseudofunctor.CoGrothendieck SectionsOf(B))
    (x' : C) (g' : x' ⟶ τ.base) (a' : A.obj.obj (op x'))
    (huniv : ∀ (x : C) (g : x ⟶ τ.base) (a : A.obj.obj (op x)),
      ∃! n : x ⟶ x', n ≫ g' = g ∧ A.obj.map n.op a' = a) :
    ∃ (s' : SectionsOf(B).obj ⟨op x'⟩)
      (Φ' : (Pseudofunctor.CoGrothendieck.map χ).obj ⟨x', s'⟩ ⟶
        (Pseudofunctor.CoGrothendieck.map χ).obj τ),
      Φ'.base = g' ∧
      ∀ (z : Pseudofunctor.CoGrothendieck SectionsOf(B))
        (Φ : (Pseudofunctor.CoGrothendieck.map χ).obj z ⟶
          (Pseudofunctor.CoGrothendieck.map χ).obj τ),
        ∃! n : z ⟶ ⟨x', s'⟩, (Pseudofunctor.CoGrothendieck.map χ).map n ≫ Φ' = Φ := by
  classical
  let P : sliceQuotientObjects J A B d τ.base := (χ.app ⟨op τ.base⟩).toFunctor.obj τ.fiber
  obtain ⟨ev, ev_toB, ev_bij, ev_nat⟩ := exists_chart_evaluation J A B d χ T τ.base P
  let e := T.trivialization τ.base τ.fiber
  -- sections of `A` over `x` are the points of the torsor over `g : x ⟶ τ.base`
  let θ (x : C) (g : x ⟶ τ.base) (a : A.obj.obj (op x)) :
      P.torsor.sheaf.obj.obj (op ((Over.map g).obj (Over.mk (𝟙 x)))) :=
    e.iso.hom.hom.hom.app _ (abelianSheafToGrpSheafObjEquiv (A.over τ.base)
      (op ((Over.map g).obj (Over.mk (𝟙 x)))) (Multiplicative.ofAdd a))
  have θ_bij (x : C) (g : x ⟶ τ.base) : Function.Bijective (θ x g) := by
    refine Function.Bijective.comp ?_ ((abelianSheafToGrpSheafObjEquiv (A.over τ.base)
      (op ((Over.map g).obj (Over.mk (𝟙 x))))).bijective.comp Multiplicative.ofAdd.bijective)
    exact ConcreteCategory.bijective_of_isIso _
  have θ_nat (x y : C) (n : x ⟶ y) (g : y ⟶ τ.base) (a : A.obj.obj (op y)) :
      P.torsor.sheaf.obj.map (Over.homMk n ((congrArg (n ≫ ·)
        (Category.id_comp g)).trans (Category.id_comp (n ≫ g)).symm) :
          (Over.map (n ≫ g)).obj (Over.mk (𝟙 x)) ⟶ (Over.map g).obj (Over.mk (𝟙 y))).op
        (θ y g a) = θ x (n ≫ g) (A.obj.map n.op a) :=
    (ConcreteCategory.congr_hom (e.iso.hom.hom.hom.naturality (Over.homMk n
      ((congrArg (n ≫ ·) (Category.id_comp g)).trans (Category.id_comp (n ≫ g)).symm) :
        (Over.map (n ≫ g)).obj (Over.mk (𝟙 x)) ⟶ (Over.map g).obj (Over.mk (𝟙 y))).op) _).symm
  let s' : SectionsOf(B).obj ⟨op x'⟩ := ULift.up (ULift.up (Discrete.mk (P.toB _ (θ x' g' a'))))
  let z' : Pseudofunctor.CoGrothendieck SectionsOf(B) := ⟨x', s'⟩
  obtain ⟨f', hf', -⟩ := ev_bij z' g' (θ x' g' a') rfl
  let Φ' : (Pseudofunctor.CoGrothendieck.map χ).obj z' ⟶
    (⟨τ.base, P⟩ : Pseudofunctor.CoGrothendieck (abelianQuotientStack J A B d)) := ⟨g', f'⟩
  have ev_comp (z : Pseudofunctor.CoGrothendieck SectionsOf(B)) (m : z ⟶ z') :
      ev z ((Pseudofunctor.CoGrothendieck.map χ).map m ≫ Φ') =
        θ z.base (m.base ≫ g') (A.obj.map m.base.op a') := by
    refine (ev_nat z z' m Φ').trans ?_
    refine Eq.trans ?_ (θ_nat z.base x' m.base g' a')
    exact congrArg _ hf'
  refine ⟨s', Φ', rfl, ?_⟩
  rintro z ⟨g, f⟩
  obtain ⟨a, ha⟩ := (θ_bij z.base g).2 (ev z ⟨g, f⟩)
  obtain ⟨n, ⟨hn, hna⟩, hnu⟩ := huniv z.base g a
  subst hn
  subst hna
  have hsec : pt (B.obj ⋙ forget AddCommGrpCat) (T := z.base) (show ULift.{max u v}
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).obj
        ⟨op z.base⟩) from z.fiber).down = B.obj.map n.op (P.toB _ (θ x' g' a')) := by
    refine (ev_toB z ⟨n ≫ g', f⟩).symm.trans ?_
    refine (congrArg (P.toB _) (ha.symm.trans (θ_nat z.base x' n g' a').symm)).trans ?_
    exact (P.toB_natural (Over.homMk n ((congrArg (n ≫ ·) (Category.id_comp g')).trans
      (Category.id_comp (n ≫ g')).symm) :
        (Over.map (n ≫ g')).obj (Over.mk (𝟙 z.base)) ⟶ (Over.map g').obj (Over.mk (𝟙 x')))
          (θ x' g' a')).symm
  let m : z ⟶ z' := ⟨n, ⟨⟨hsec⟩⟩⟩
  refine ⟨m, ?_, fun m' hm' => sectionTotal_hom_ext B _ _ (hnu _ ?_)⟩
  · let F := ((Pseudofunctor.CoGrothendieck.map χ).map m ≫ Φ').fiber
    have hF : F = f := (ev_bij z (n ≫ g') (ev z ⟨n ≫ g', f⟩)
      (ev_toB z ⟨n ≫ g', f⟩)).unique
      ((ev_comp z m).trans ha) rfl
    exact congrArg (fun k => (⟨n ≫ g', k⟩ : (Pseudofunctor.CoGrothendieck.map χ).obj z ⟶
      (⟨τ.base, P⟩ : Pseudofunctor.CoGrothendieck (abelianQuotientStack J A B d)))) hF
  · have aux : ∀ Ψ : (Pseudofunctor.CoGrothendieck.map χ).obj z ⟶
        (⟨τ.base, P⟩ : Pseudofunctor.CoGrothendieck (abelianQuotientStack J A B d)),
        Ψ = ⟨n ≫ g', f⟩ → ∀ c, θ z.base Ψ.base c = ev z Ψ →
          Ψ.base = n ≫ g' ∧ c = A.obj.map n.op a' := by
      rintro _ rfl c hc
      exact ⟨rfl, (θ_bij z.base (n ≫ g')).1 (hc.trans ha.symm)⟩
    exact aux _ hm' _ (ev_comp z m').symm

end HodgeAtoms.Stack
