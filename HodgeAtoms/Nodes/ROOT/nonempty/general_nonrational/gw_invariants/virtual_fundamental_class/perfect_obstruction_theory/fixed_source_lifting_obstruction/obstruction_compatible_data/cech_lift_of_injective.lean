module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.cech_cochain_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.with_terminal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_total_augmentations_public.siteCechTotalAugmentations
import Mathlib.Algebra.Homology.ShortComplex.Ab

public section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.PseudoTorsor

universe w v u

/-- For a short exact sequence whose middle sheaf is injective and a pseudo-torsor under its
first sheaf, the section-difference cocycle on a family `U` becomes a coboundary in the
Čech complex of the middle sheaf on the site with a terminal object adjoined. -/
theorem exists_withTerminal_cech_coboundary_of_injective
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasFiniteProducts (WithTerminal C)]
    [HasSheafify J AddCommGrpCat.{max u v w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{max u v w})}
    [Injective S.X₂]
    {ι : Type (max u v w)} (U : ι → C)
    (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj S.X₁))
    (s : ∀ i, P.sheaf.obj.obj (op (U i))) :
    ∃ t : ((cechComplexFunctor (WithTerminal.incl.obj ∘ U)).obj
        (HodgeAtoms.siteCechPresheaf.obj S.X₂)).X 0,
      ((cechComplexFunctor (WithTerminal.incl.obj ∘ U)).obj
          (HodgeAtoms.siteCechPresheaf.obj S.X₂)).d 0 1 t =
        ((cechComplexFunctor (WithTerminal.incl.obj ∘ U)).map
            (HodgeAtoms.siteCechPresheaf.map S.f)).f 1
          ((P.withTerminal S.X₁).sectionDifferenceCechCochain
            (WithTerminal.incl.obj ∘ U) s) := by
  let U' := WithTerminal.incl.obj ∘ U
  let F2 : Sheaf (⊥ : GrothendieckTopology (WithTerminal C)) AddCommGrpCat.{max u v w} :=
    ⟨HodgeAtoms.siteCechPresheaf.obj S.X₂, Presheaf.isSheaf_bot _⟩
  let K2 := (cechComplexFunctor U').obj F2.obj
  let δ := (P.withTerminal S.X₁).sectionDifferenceCechCochain U' s
  let φ : (cechComplexFunctor U').obj (HodgeAtoms.siteCechPresheaf.obj S.X₁) ⟶ K2 :=
    (cechComplexFunctor U').map (HodgeAtoms.siteCechPresheaf.map S.f)
  haveI : Injective (HodgeAtoms.siteCechPresheaf.obj S.X₂) :=
    HodgeAtoms.siteCechPresheaf_injective_obj_public S.X₂
  have hδ : ((cechComplexFunctor U').obj (HodgeAtoms.siteCechPresheaf.obj S.X₁)).d 1 2 δ = 0 :=
    ((P.withTerminal S.X₁).sectionDifferenceCechCochain_laws U' s).1
  have hcycle : K2.d 1 2 (φ.f 1 δ) = 0 := by
    have h := φ.comm 1 2
    have hc := congrArg (fun g : ((cechComplexFunctor U').obj
        (HodgeAtoms.siteCechPresheaf.obj S.X₁)).X 1 ⟶ K2.X 2 =>
          (ConcreteCategory.hom g) δ) h
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hc
    rw [hc, hδ]
    change (ConcreteCategory.hom (φ.f 2)) (0 : _) = 0
    exact map_zero _
  have hex : K2.ExactAt 1 :=
    HodgeAtoms.siteCechPositiveExact_public U' (HodgeAtoms.siteCechPresheaf.obj S.X₂) 0
  let Sc := K2.sc' 0 1 2
  have hExactSc : Sc.Exact := by
    rw [← HomologicalComplex.exactAt_iff' K2 0 1 2
      (by simp : (ComplexShape.up ℕ).prev 1 = 0)
      (by simp : (ComplexShape.up ℕ).next 1 = 2)]
    exact hex
  have hmem : (ConcreteCategory.hom Sc.g) (φ.f 1 δ) = 0 := by
    change (ConcreteCategory.hom (K2.d 1 2)) (φ.f 1 δ) = 0
    exact hcycle
  obtain ⟨t, ht⟩ := (ShortComplex.ab_exact_iff (S := Sc)).1 hExactSc (φ.f 1 δ) hmem
  have hval : (ConcreteCategory.hom (K2.d 0 1)) t = φ.f 1 δ := by
    change (ConcreteCategory.hom Sc.f) t = φ.f 1 δ at ht
    exact ht
  exact ⟨t, hval⟩

end HodgeAtoms.PseudoTorsor
