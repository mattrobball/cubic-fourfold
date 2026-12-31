module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section_eq_cast
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section.api
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackUnitGenerators
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The local span of basic pullback sections is an epimorphism: the adjunction
unit lands in that local span after transpose and cast-evaluation. -/
theorem stackFiniteLocallyFree_etalePullback_basicSpan_localSpan_epi
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X) :
    let M := (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale F))
    let T : ∀ W' : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ, Set (M.val.obj W') :=
      fun W' => { b | ∃ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V))
        (p : ((sectionPairFunctor g hX hX').obj V).obj.obj W'),
          b = stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F V s W'.unop p }
    Epi (Stacks.SheafOfModules.localSpan M T).ι := by
  intro M T
  have hepi_abs :
      ∀ (L : SheafOfModules.{u + 1}
            (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⥤
          SheafOfModules.{u + 1}
            (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))
        (adj : L ⊣ Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX'))
        (M₀ : SheafOfModules.{u + 1}
          (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
        (T' : ∀ W' : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ,
          Set ((L.obj M₀).val.obj W')),
        (∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
          (tV : ((𝟭 (SheafOfModules.{u + 1}
            (TauCeti.SheafOfModules.ringCatSheaf
              (structureSheafCommRing X.toSchPseudofunctor)))).obj M₀).val.obj (op V)),
          ∃ (tV' : ((𝟭 (SheafOfModules.{u + 1}
            (TauCeti.SheafOfModules.ringCatSheaf
              (structureSheafCommRing X.toSchPseudofunctor)))).obj M₀).val.obj (op V)),
            tV' = tV ∧
            ∀ (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
              (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)),
              ∃ (b : (L.obj M₀).val.obj (op W)),
                b ∈ T' (op W) ∧
                b = etaleDirectImageCastEval g hX hX' V
                  ((adj.unit.app M₀).val.app (op V) tV') W p) →
        Epi (Stacks.SheafOfModules.localSpan (L.obj M₀) T').ι := by
    intro L adj M₀ T' hmem
    have hcast_inj : ∀ {α β : Type (u + 1)} (h : α = β) (a b : α),
        cast h a = cast h b → a = b := by
      intro α β h a b hab
      cases h
      exact hab
    have hzero : ∀ {B : SheafOfModules.{u + 1}
          (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))}
        (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
        (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)),
        etaleDirectImageCastEval g hX hX' V
          (0 : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj
            B).val.obj (op V)) W p = 0 := by
      intro B V W p
      have h1 : ((((Sheaf.moduleDirectImage
          (inducedEtaleRingedToposMorphism g hX hX')).map (0 : B ⟶ B)).val.app (op V)).hom 0) =
          0 :=
        map_zero _
      have h2 : ((0 : B ⟶ B).val.app (op W))
          (etaleDirectImageCastEval g hX hX' V
            (0 : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj
              B).val.obj (op V)) W p) = 0 := by
        change ((0 : B.val ⟶ B.val).app (op W)).hom _ = 0
        rw [PresheafOfModules.zero_app]
        rfl
      exact (congrArg (fun z => etaleDirectImageCastEval g hX hX' V z W p) h1.symm).trans
        ((etaleDirectImageCastEval_transpose_gen g hX hX' (0 : B ⟶ B) V 0 W p).symm.trans h2)
    have hdeterm : ∀ {B : SheafOfModules.{u + 1}
          (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))}
        (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (y : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj B).val.obj
          (op V)),
        (∀ (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
          (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)),
          etaleDirectImageCastEval g hX hX' V y W p = 0) → y = 0 := by
      intro B V y hy
      apply hcast_inj (inducedEtaleDirectImage_obj_eq g hX hX' B (op V))
      apply CategoryTheory.Sheaf.hom_ext
      ext W' p
      obtain ⟨W⟩ := W'
      show (cast (inducedEtaleDirectImage_obj_eq g hX hX' B (op V)) y).hom.app (op W) p =
        (cast (inducedEtaleDirectImage_obj_eq g hX hX' B (op V))
          (0 : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj
            B).val.obj (op V))).hom.app (op W) p
      rw [← etaleDirectImageCastEval_eq_cast, ← etaleDirectImageCastEval_eq_cast, hy W p,
        hzero V W p]
    have : (Sheaf.moduleDirectImage
        (inducedEtaleRingedToposMorphism g hX hX')).Additive := Child1 _
    refine Stacks.Adjunction.epi_of_unit_comp_map_eq_zero adj
      (Stacks.SheafOfModules.localSpan (L.obj M₀) T').ι ?_
    intro Z gz hgz
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro Vop
    obtain ⟨V⟩ := Vop
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro tV
    obtain ⟨tV', rfl, htV'⟩ := hmem V tV
    change ((((Sheaf.moduleDirectImage
        (inducedEtaleRingedToposMorphism g hX hX')).map gz).val.app (op V)).hom
      ((adj.unit.app M₀).val.app (op V) tV')) =
      ((0 : M₀.val ⟶ ((Sheaf.moduleDirectImage
        (inducedEtaleRingedToposMorphism g hX hX')).obj Z).val).app (op V)).hom tV'
    rw [PresheafOfModules.zero_app]
    change ((((Sheaf.moduleDirectImage
        (inducedEtaleRingedToposMorphism g hX hX')).map gz).val.app (op V)).hom
      ((adj.unit.app M₀).val.app (op V) tV')) = 0
    apply hdeterm V
    intro W p
    obtain ⟨b, hbT, hbeq⟩ := htV' W p
    exact (etaleDirectImageCastEval_transpose_gen g hX hX' gz V
        ((adj.unit.app M₀).val.app (op V) tV') W p).symm.trans
      ((congrArg (gz.val.app (op W)) hbeq.symm).trans
        (Stacks.SheafOfModules.apply_eq_zero_of_mem_localSpan gz hgz
          (Stacks.SheafOfModules.mem_localSpan (N := L.obj M₀) (T := T') hbT)))
  refine hepi_abs
    (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X'.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hX'))
    (Sheaf.modulePullbackDirectImageAdjunction
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X'.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hX'))
    ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale F))
    T ?_
  intro V tV
  have hsurj : Function.Surjective
      (stackFiniteLocallyFree_toEtaleSection F (op V) :
        ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V) →
          (stackFiniteLocallyFree_toEtale F).val.obj (op V)) :=
    (stackFiniteLocallyFree_toEtaleSection_bijective F (op V)).2
  obtain ⟨s, hs⟩ := hsurj (cast (restrictScalars_etale_obj_eq hX F (op V)) tV)
  refine ⟨cast (restrictScalars_etale_obj_eq hX F (op V)).symm
      (stackFiniteLocallyFree_toEtaleSection F (op V) s), ?_,
    fun W p => ⟨stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F V s W p,
      ⟨V, s, p, rfl⟩,
      stackFiniteLocallyFree_etalePullbackBasicSection_eq_cast g hX hX' F V s W p⟩⟩
  have hcast_symm : ∀ {α β : Type (u + 1)} (h : α = β) (a : α),
      cast h.symm (cast h a) = a := by
    intro α β h a; cases h; rfl
  exact (congrArg (cast (restrictScalars_etale_obj_eq hX F (op V)).symm) hs).trans
    (hcast_symm (restrictScalars_etale_obj_eq hX F (op V)) tV)

end HodgeAtoms.Stack
