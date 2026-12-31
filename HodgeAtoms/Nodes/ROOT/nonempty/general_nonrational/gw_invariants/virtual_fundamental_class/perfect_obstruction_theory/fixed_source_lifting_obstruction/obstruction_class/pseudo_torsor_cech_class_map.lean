module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_etale_class
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.cech_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.section_difference_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.site_cech_comparison_naturality_refinement
public import Mathlib.Algebra.Category.Grp.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic

public section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.PseudoTorsor

universe w v u

/-- The derived Čech class is natural for an equivariant map of pseudo-torsors over a map
of coefficient sheaves: the class of the image sections is the induced cohomology map of
the original class. -/
@[blueprint "pseudo_torsor_cech_class_map"]
theorem derivedCechClass_map
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasFiniteProducts (WithTerminal C)] [HasSheafify J AddCommGrpCat.{max u v w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{max u v w})]
    [HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max u v w})]
    {F F' : Sheaf J AddCommGrpCat.{max u v w}} {ι : Type (max u v w)}
    (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F))
    (P' : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F'))
    (φ : F ⟶ F') (ψ : P.sheaf ⟶ P'.sheaf)
    (hψ : ∀ (U : Cᵒᵖ) (a : ((abelianSheafToGrpSheaf J).obj F).obj.obj U)
        (s : P.sheaf.obj.obj U),
      ψ.hom.app U (a • s) =
        (((abelianSheafToGrpSheaf J).map φ).hom.app U a) • ψ.hom.app U s)
    (U : ι → C) (hU : J.CoversTop U) (s : ∀ i, P.sheaf.obj.obj (op (U i))) :
    derivedCechClass.{max u v w, w} P' U hU (fun i => ψ.hom.app (op (U i)) (s i)) =
      Sheaf.H.map φ 1 (derivedCechClass.{max u v w, w} P U hU s) := by
  -- Transport of the Čech class along a coefficient map, over an abstract site.
  have htransport : ∀ {D : Type u} [Category.{v} D] [HasFiniteProducts D]
      {JD : GrothendieckTopology D} {FD FD' : Sheaf JD AddCommGrpCat.{max u v w}}
      (PD : PseudoTorsor ((abelianSheafToGrpSheaf JD).obj FD))
      (PD' : PseudoTorsor ((abelianSheafToGrpSheaf JD).obj FD'))
      (φD : FD ⟶ FD') (ψD : PD.sheaf ⟶ PD'.sheaf)
      (hψD : ∀ (U : Dᵒᵖ) (a : ((abelianSheafToGrpSheaf JD).obj FD).obj.obj U)
          (s : PD.sheaf.obj.obj U),
        ψD.hom.app U (a • s) =
          (((abelianSheafToGrpSheaf JD).map φD).hom.app U a) • ψD.hom.app U s)
      (U' : ι → D) (s' : ∀ i, PD.sheaf.obj.obj (op (U' i))),
      HomologicalComplex.homologyMap ((cechComplexFunctor U').map φD.hom) 1
          (PD.sectionDifferenceCechClass U' s') =
        PD'.sectionDifferenceCechClass U' (fun i => ψD.hom.app (op (U' i)) (s' i)) := by
    intro D _ _ JD FD FD' PD PD' φD ψD hψD U' s'
    have hπ : ∀ {FQ : Sheaf JD AddCommGrpCat.{max u v w}}
        (Q : PseudoTorsor ((abelianSheafToGrpSheaf JD).obj FQ))
        (t : Fin 2 → ι) (r : ∀ i, Q.sheaf.obj.obj (op (U' i))),
        Limits.Pi.π (fun t : Fin 2 → ι => FQ.obj.obj (op (∏ᶜ fun j => U' (t j)))) t
            (Q.sectionDifferenceCechCochain U' r) =
          ((abelianSheafToGrpSheafObjEquiv FQ (op (∏ᶜ fun j => U' (t j)))).symm
            (Q.sectionDifference
              (Q.sheaf.obj.map (Limits.Pi.π (U' ∘ t) 0).op (r (t 0)))
              (Q.sheaf.obj.map (Limits.Pi.π (U' ∘ t) 1).op (r (t 1))))).toAdd := by
      intro FQ Q t r
      unfold sectionDifferenceCechCochain
      erw [← AddCommGrpCat.uliftZMultiplesAddEquiv_comp]
      erw [Limits.Pi.lift_comp_π]
      erw [AddEquiv.apply_symm_apply]
      rfl
    have hmapdiff : ∀ {W : Dᵒᵖ} (p q : PD.sheaf.obj.obj W),
        φD.hom.app W (((abelianSheafToGrpSheafObjEquiv FD W).symm
          (PD.sectionDifference p q)).toAdd) =
        ((abelianSheafToGrpSheafObjEquiv FD' W).symm
          (PD'.sectionDifference (ψD.hom.app W p) (ψD.hom.app W q))).toAdd := by
      intro W p q
      have hsd : PD'.sectionDifference (ψD.hom.app W p) (ψD.hom.app W q) =
          ((abelianSheafToGrpSheaf JD).map φD).hom.app W (PD.sectionDifference p q) := by
        refine ((sectionDifference_laws PD').1 _ _ _).2 ?_
        rw [← hψD W (PD.sectionDifference p q) q]
        congr 1
        exact ((sectionDifference_laws PD).1 p q _).1 rfl
      rw [hsd]
      have hkey : (abelianSheafToGrpSheafObjEquiv FD' W).symm
            (((abelianSheafToGrpSheaf JD).map φD).hom.app W (PD.sectionDifference p q)) =
          Multiplicative.ofAdd (φD.hom.app W
            (((abelianSheafToGrpSheafObjEquiv FD W).symm
              (PD.sectionDifference p q)).toAdd)) := rfl
      rw [hkey, toAdd_ofAdd]
    have hδ : ((cechComplexFunctor U').map φD.hom).f 1
          (PD.sectionDifferenceCechCochain U' s') =
        PD'.sectionDifferenceCechCochain U'
          (fun i => ψD.hom.app (op (U' i)) (s' i)) := by
      have pi_elem_ext {β : Type (max u v w)} (G : β → AddCommGrpCat.{max u v w})
          {x y : ↑(∏ᶜ G)} (h : ∀ b, Limits.Pi.π G b x = Limits.Pi.π G b y) : x = y := by
        apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm.injective
        refine Limits.Pi.hom_ext _ _ fun b => ?_
        apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
        rw [AddCommGrpCat.uliftZMultiplesAddEquiv_comp,
          AddCommGrpCat.uliftZMultiplesAddEquiv_comp,
          AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, h]
      refine pi_elem_ext (fun t : Fin 2 → ι => FD'.obj.obj (op (∏ᶜ fun j => U' (t j)))) fun t => ?_
      have e1 : Limits.Pi.π (fun t : Fin 2 → ι => FD'.obj.obj (op (∏ᶜ fun j => U' (t j)))) t
            (((cechComplexFunctor U').map φD.hom).f 1
              (PD.sectionDifferenceCechCochain U' s')) =
          φD.hom.app (op (∏ᶜ fun j => U' (t j)))
            (Limits.Pi.π (fun t : Fin 2 → ι => FD.obj.obj (op (∏ᶜ fun j => U' (t j)))) t
              (PD.sectionDifferenceCechCochain U' s')) :=
        ConcreteCategory.congr_hom
          (TauCeti.CategoryTheory.cechComplexFunctor_map_f_π U' FD.obj φD.hom 1 t) _
      rw [e1, hπ PD t s', hπ PD' t (fun i => ψD.hom.app (op (U' i)) (s' i)), hmapdiff]
      congr 1
      congr 1
      congr 1
      · exact ConcreteCategory.congr_hom (ψD.hom.naturality _) _
      · exact ConcreteCategory.congr_hom (ψD.hom.naturality _) _
    have hδ0U : (((cechComplexFunctor U').obj FD.obj).d 1 2)
        (PD.sectionDifferenceCechCochain U' s') = 0 :=
      (PD.sectionDifferenceCechCochain_laws U' s').1
    have hδ0V : (((cechComplexFunctor U').obj FD'.obj).d 1 2)
        (PD'.sectionDifferenceCechCochain U'
          (fun i => ψD.hom.app (op (U' i)) (s' i))) = 0 :=
      (PD'.sectionDifferenceCechCochain_laws U' _).1
    have hkU : (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm
          (PD.sectionDifferenceCechCochain U' s') ≫
        ((cechComplexFunctor U').obj FD.obj).d 1 2 = 0 := by
      apply ConcreteCategory.hom_ext
      intro x
      change (((cechComplexFunctor U').obj FD.obj).d 1 2)
        (((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm
          (PD.sectionDifferenceCechCochain U' s')).hom x) = 0
      have hx : (((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm
          (PD.sectionDifferenceCechCochain U' s')).hom x) =
          x.down • (PD.sectionDifferenceCechCochain U' s') :=
        AddCommGrpCat.uliftZMultiplesAddEquiv_symm_apply_hom_apply _ _ x
      rw [hx, map_zsmul, hδ0U, zsmul_zero]
    have hkV : (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm
          (PD'.sectionDifferenceCechCochain U'
            (fun i => ψD.hom.app (op (U' i)) (s' i))) ≫
        ((cechComplexFunctor U').obj FD'.obj).d 1 2 = 0 := by
      apply ConcreteCategory.hom_ext
      intro x
      change (((cechComplexFunctor U').obj FD'.obj).d 1 2)
        (((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm
          (PD'.sectionDifferenceCechCochain U'
            (fun i => ψD.hom.app (op (U' i)) (s' i)))).hom x) = 0
      have hx : (((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm
          (PD'.sectionDifferenceCechCochain U'
            (fun i => ψD.hom.app (op (U' i)) (s' i)))).hom x) =
          x.down • (PD'.sectionDifferenceCechCochain U'
            (fun i => ψD.hom.app (op (U' i)) (s' i))) :=
        AddCommGrpCat.uliftZMultiplesAddEquiv_symm_apply_hom_apply _ _ x
      rw [hx, map_zsmul, hδ0V, zsmul_zero]
    have hclassU : PD.sectionDifferenceCechClass U' s' =
        AddCommGrpCat.uliftZMultiplesAddEquiv _
          ((((cechComplexFunctor U').obj FD.obj).liftCycles'
            ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm
              (PD.sectionDifferenceCechCochain U' s')) 2 (by rfl) hkU ≫
            ((cechComplexFunctor U').obj FD.obj).homologyπ 1)) :=
      PD.sectionDifferenceCechClass_apply U' s'
    have hclassV : PD'.sectionDifferenceCechClass U'
          (fun i => ψD.hom.app (op (U' i)) (s' i)) =
        AddCommGrpCat.uliftZMultiplesAddEquiv _
          ((((cechComplexFunctor U').obj FD'.obj).liftCycles'
            ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm
              (PD'.sectionDifferenceCechCochain U'
                (fun i => ψD.hom.app (op (U' i)) (s' i)))) 2 (by rfl) hkV ≫
            ((cechComplexFunctor U').obj FD'.obj).homologyπ 1)) :=
      PD'.sectionDifferenceCechClass_apply U' _
    rw [hclassU, hclassV, ← AddCommGrpCat.uliftZMultiplesAddEquiv_comp]
    apply congrArg (AddCommGrpCat.uliftZMultiplesAddEquiv _)
    rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc]
    refine congrArg (· ≫ ((cechComplexFunctor U').obj FD'.obj).homologyπ 1) ?_
    apply (cancel_mono (((cechComplexFunctor U').obj FD'.obj).iCycles 1)).mp
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc,
      HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i]
    apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
    rw [AddCommGrpCat.uliftZMultiplesAddEquiv_comp, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply]
    exact hδ
  let FD : Sheaf (⊥ : GrothendieckTopology (WithTerminal C)) AddCommGrpCat.{max u v w} :=
    ⟨HodgeAtoms.siteCechPresheaf.obj F, Presheaf.isSheaf_bot _⟩
  let FD' : Sheaf (⊥ : GrothendieckTopology (WithTerminal C)) AddCommGrpCat.{max u v w} :=
    ⟨HodgeAtoms.siteCechPresheaf.obj F', Presheaf.isSheaf_bot _⟩
  let φD : FD ⟶ FD' := ⟨HodgeAtoms.siteCechPresheaf.map φ⟩
  let ψD : (P.withTerminal F).sheaf ⟶ (P'.withTerminal F').sheaf := by
    refine ⟨{ app := fun Z => ?_, naturality := ?_ }⟩
    · cases Z with
      | op x =>
        cases x with
        | of V => exact ψ.hom.app (Opposite.op V)
        | star => exact ↾fun x => x.elim
    · intro Z1 Z2 k
      obtain ⟨V1 | -⟩ := Z1 <;> obtain ⟨V2 | -⟩ := Z2
      · exact ψ.hom.naturality _
      · exact PEmpty.elim k.unop
      · apply ConcreteCategory.hom_ext; intro x; exact PEmpty.elim x
      · apply ConcreteCategory.hom_ext; intro x; exact PEmpty.elim x
  have hψD : ∀ (Z : (WithTerminal C)ᵒᵖ)
      (a : ((abelianSheafToGrpSheaf (⊥ : GrothendieckTopology (WithTerminal C))).obj FD).obj.obj Z)
      (s : (P.withTerminal F).sheaf.obj.obj Z),
      ψD.hom.app Z (a • s) =
        (((abelianSheafToGrpSheaf _).map φD).hom.app Z a) • ψD.hom.app Z s := by
    intro Z a s
    obtain ⟨V | -⟩ := Z
    · exact hψ (Opposite.op V) _ s
    · exact s.elim
  have hmain := htransport (P.withTerminal F) (P'.withTerminal F') φD ψD hψD
    (WithTerminal.incl.obj ∘ U) s
  have hnat := (HodgeAtoms.Stack.siteCechComparisonNaturalityRefinement C J).1
    (FormalCoproduct.mk ι U) hU φ 1
  have hx := ConcreteCategory.congr_hom hnat
    ((P.withTerminal F).sectionDifferenceCechClass (WithTerminal.incl.obj ∘ U) s)
  simp only [CategoryTheory.ConcreteCategory.comp_apply, AddCommGrpCat.ofHom_comp] at hx
  unfold derivedCechClass
  change HodgeAtoms.siteCechToSheafCohomology U hU F' 1
      ((P'.withTerminal F').sectionDifferenceCechClass (WithTerminal.incl.obj ∘ U)
        (fun i => ψD.hom.app (op ((WithTerminal.incl.obj ∘ U) i)) (s i))) = _
  rw [← hmain]
  exact hx

end HodgeAtoms.PseudoTorsor
