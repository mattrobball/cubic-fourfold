module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_section_iso_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_bundle_chart_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

/-- Descent using one detecting section on each chart, such as the
tautological section on its normal cone. -/
theorem exists_sectionIso_of_chart_tests {Z Z' : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom Z Z')
    (E : StackFiniteLocallyFreeModule Z) (E' : StackFiniteLocallyFreeModule Z')
    {I : Type*} (u : I → Z.toSchPseudofunctor.CoGrothendieck)
    (hcov : ((forget Z.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology).CoversTop u)
    (href : ∀ (i j : I) (w : Z.toSchPseudofunctor.CoGrothendieck)
      (g : w ⟶ u i) (g' : w ⟶ u j) (p : w.base),
      ∃ (v : Z.toSchPseudofunctor.CoGrothendieck) (f : v ⟶ w) (k : I)
        (d : v ⟶ u k) (l : u k ⟶ u i) (l' : u k ⟶ u j),
        Etale f.base ∧ p ∈ Set.range f.base ∧ f ≫ g = d ≫ l ∧ f ≫ g' = d ≫ l')
    (ψ : ∀ i, E.pullback (u i) ≅ E'.pullback ((map e).obj (u i)))
    (x : I → Z.toSchPseudofunctor.CoGrothendieck) (a : ∀ i, x i ⟶ u i)
    (s : ∀ i, (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op (x i)))
    (huniq : ∀ (i : I) (φ : E.pullback (u i) ⟶ E'.pullback ((map e).obj (u i))),
      chartSectionTransfer e E E' (a i) φ (s i) =
        chartSectionTransfer e E E' (a i) (ψ i).hom (s i) → φ = (ψ i).hom)
    (htest : ∀ (k i : I) (l : u k ⟶ u i),
      chartSectionTransfer e E E' (a k ≫ l) (ψ i).hom (s k) =
        chartSectionTransfer e E E' (a k) (ψ k).hom (s k)) :
    ∃ α : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) ≅
        (map e).op ⋙ (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat),
      ∀ (i : I) {w : Z.toSchPseudofunctor.CoGrothendieck} (b : w ⟶ u i)
        (t : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op w)),
        α.hom.app (op w) t = chartSectionTransfer e E E' b (ψ i).hom t := by
  have restrict (k i : I) (l : u k ⟶ u i) {v : Z.toSchPseudofunctor.CoGrothendieck}
      (d : v ⟶ u k)
      (t : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op v)) :
      chartSectionTransfer e E E' (d ≫ l) (ψ i).hom t =
        chartSectionTransfer e E E' d (ψ k).hom t := by
    have h := htest k i l
    rw [chartSectionTransfer_comp_eq] at h
    rw [chartSectionTransfer_comp_eq, huniq k _ h]
  refine exists_sectionIso_of_etaleCover e E E' u hcov ψ ?_
  intro i j w g g' t
  let J := (forget Z.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology
  let F := (map e).op ⋙ E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  have hF : Presheaf.IsSheaf J F := by
    have : Limits.PreservesLimitsOfSize.{u, u + 1} (CategoryTheory.forget AddCommGrpCat.{u}) :=
      inferInstance
    exact Presheaf.isSheaf_comp_of_isSheaf _ _ (CategoryTheory.forget AddCommGrpCat.{u})
      (stackFiniteLocallyFree_pullback_isSheaf e E')
  let S : Sieve w := Presheaf.equalizerSieve (F := F) (X := op w)
    (chartSectionTransfer e E E' g (ψ i).hom t) (chartSectionTransfer e E E' g' (ψ j).hom t)
  have hS : S ∈ J w := by
    choose v f k d l l' hf hr hg hg' using href i j w g g'
    have hc : Presieve.ofArrows (fun p : w.base => (v p).base) (fun p => (f p).base) ∈
        Scheme.fppfPrecoverage w.base :=
      (Scheme.ofArrows_mem_precoverage_iff _).2
        ⟨fun p => ⟨p, hr p⟩, fun p =>
          letI : Etale (f p).base := hf p
          ⟨inferInstance, inferInstance⟩⟩
    refine Functor.mem_restrictedTopology_of_functorPushforward_mem ?_
    refine Scheme.fppfTopology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck hc)
    refine (Sieve.generate_le_iff _ _).2 ?_
    rintro _ _ ⟨p⟩
    refine ⟨v p, f p, 𝟙 _, ?_, (Category.id_comp _).symm⟩
    refine (chartSectionTransfer_natural e E E' (f p) g (ψ i).hom t).symm.trans
      (Eq.trans ?_ (chartSectionTransfer_natural e E E' (f p) g' (ψ j).hom t))
    rw [hg p, hg' p, restrict (k p) i (l p), restrict (k p) j (l' p)]
  exact ((isSheaf_iff_isSheaf_of_type J F).1 hF S hS).isSeparatedFor.ext fun _ _ h => h

/-- It suffices to compare two natural families of sections on one universal
test object above each chart. -/
theorem exists_sectionIso_of_terminal_tests {Z Z' : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom Z Z')
    (E : StackFiniteLocallyFreeModule Z) (E' : StackFiniteLocallyFreeModule Z')
    {I : Type*} (u : I → Z.toSchPseudofunctor.CoGrothendieck)
    (hcov : ((forget Z.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology).CoversTop u)
    (href : ∀ (i j : I) (w : Z.toSchPseudofunctor.CoGrothendieck)
      (g : w ⟶ u i) (g' : w ⟶ u j) (p : w.base),
      ∃ (v : Z.toSchPseudofunctor.CoGrothendieck) (f : v ⟶ w) (k : I)
        (d : v ⟶ u k) (l : u k ⟶ u i) (l' : u k ⟶ u j),
        Etale f.base ∧ p ∈ Set.range f.base ∧ f ≫ g = d ≫ l ∧ f ≫ g' = d ≫ l')
    (ψ : ∀ i, E.pullback (u i) ≅ E'.pullback ((map e).obj (u i)))
    {C V : StackInGroupoids.{u}} (b : StackInGroupoids.Hom C V) (π : StackInGroupoids.Hom V Z)
    (y : I → C.toSchPseudofunctor.CoGrothendieck)
    (a : ∀ i, (map π).obj ((map b).obj (y i)) ⟶ u i)
    (lift : ∀ (i : I) (z : C.toSchPseudofunctor.CoGrothendieck)
      (g : (map π).obj ((map b).obj z) ⟶ u i),
      ∃ f : z ⟶ y i, (map π).map ((map b).map f) ≫ a i = g)
    (s : ∀ z, (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj
      (op ((map π).obj ((map b).obj z))))
    (t : ∀ z, (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj
      (op ((map e).obj ((map π).obj ((map b).obj z)))))
    (hs : ∀ {z z'} (f : z ⟶ z'),
      (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((map π).map ((map b).map f)).op (s z') = s z)
    (ht : ∀ {z z'} (f : z ⟶ z'),
      (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((map e).map ((map π).map ((map b).map f))).op (t z') = t z)
    (htest : ∀ i, chartSectionTransfer e E E' (a i) (ψ i).hom (s (y i)) = t (y i))
    (huniq : ∀ (i : I) (φ : E.pullback (u i) ⟶ E'.pullback ((map e).obj (u i))),
      chartSectionTransfer e E E' (a i) φ (s (y i)) = t (y i) → φ = (ψ i).hom) :
    ∃ α : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) ≅
        (map e).op ⋙ (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat),
      ∀ z, α.hom.app (op ((map π).obj ((map b).obj z))) (s z) = t z := by
  let P := map b ⋙ map π
  let F := (map e).op ⋙ E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  have hall (i : I) (z : C.toSchPseudofunctor.CoGrothendieck) (g : P.obj z ⟶ u i) :
      chartSectionTransfer e E E' g (ψ i).hom (s z) = t z := by
    obtain ⟨f, rfl⟩ := lift i z g
    have h := chartSectionTransfer_natural e E E' (P.map f) (a i) (ψ i).hom (s (y i))
    rw [htest i] at h
    exact (congrArg (chartSectionTransfer e E E' (P.map f ≫ a i) (ψ i).hom)
      (hs f).symm).trans (h.trans (ht f))
  obtain ⟨α, hα⟩ := exists_sectionIso_of_chart_tests e E E' u hcov href ψ
    (fun i => P.obj (y i)) a (fun i => s (y i))
    (fun i φ h => huniq i φ (h.trans (htest i)))
    (fun k i l => (hall i (y k) (a k ≫ l)).trans (htest k).symm)
  refine ⟨α, fun z => ?_⟩
  let J := (forget Z.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology
  have hF : Presheaf.IsSheaf J F := by
    have : Limits.PreservesLimitsOfSize.{u, u + 1} (CategoryTheory.forget AddCommGrpCat.{u}) :=
      inferInstance
    exact Presheaf.isSheaf_comp_of_isSheaf _ _ (CategoryTheory.forget AddCommGrpCat.{u})
      (stackFiniteLocallyFree_pullback_isSheaf e E')
  refine ((isSheaf_iff_isSheaf_of_type J F).1 hF _ (hcov (P.obj z))).isSeparatedFor.ext ?_
  rintro v g ⟨i, ⟨d⟩⟩
  let z' := domainCartesianLift z.fiber g.base
  let f : z' ⟶ z := cartesianLift z.fiber g.base
  obtain ⟨l, hl, hlg⟩ := StackBigFlatSite.factor_over Z.toSchPseudofunctor Z.isGroupoid
    (P.map f) g (𝟙 _) (Category.id_comp _)
  have : IsGroupoid (Z.toSchPseudofunctor.obj ⟨op (P.obj z').base⟩) := Z.isGroupoid _
  have : IsIso l := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_of_isIso_base_of_isIso_fiber
    l (by rw [hl]; exact (Iso.refl v.base).isIso_hom) (by infer_instance)
  apply (ConcreteCategory.bijective_of_isIso (F.map l.op)).1
  have hcomp (x : F.obj (op (P.obj z))) : F.map l.op (F.map g.op x) = F.map (P.map f).op x := by
    rw [← hlg, op_comp, CategoryTheory.Functor.map_comp]
    rfl
  rw [hcomp, hcomp]
  have hnat : α.hom.app (op (P.obj z')) (s z') =
      F.map (P.map f).op (α.hom.app (op (P.obj z)) (s z)) :=
    (congrArg (α.hom.app (op (P.obj z'))) (hs f).symm).trans
      (α.hom.naturality_apply (P.map f).op (s z))
  exact hnat.symm.trans ((hα i (l ≫ d) (s z')).trans
    ((hall i z' (l ≫ d)).trans (ht f).symm))

end HodgeAtoms.Stack
