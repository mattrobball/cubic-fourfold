module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.def.standard_projective_line_scaling_action
public import HodgeAtoms.Nodes.def.standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.def.standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.flf_dual_compare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_geometry_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.hyperplane_ideal_linearization_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.hyperplane_linearization_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.split_linearization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.dual_linearization_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_normal_inclusion

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "pback" => Scheme.Modules.pullback

-- The linearization of the dual uses the inverse of the original action on sheaves.
local notation "dualMap[" f "," X "]" =>
  NatTrans.app (MonoidalClosed.pre f) (𝟙_ (Scheme.Modules X))

local notation "pc" => Scheme.Modules.pullbackComp
local notation "P1" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "dm[" f "]" => (MonoidalClosed.pre f).app (𝟙_ _)

/-- The torus character of weight `n` on the one dimensional split torus. -/
local notation "chr[" n "]" =>
  (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
    (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of
      (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) n)) 1))

/-- The identification of the pulled back dual line bundle with the dual of the pullback. -/
local notation "dKof" j:max L:max =>
  (eqToIso (InvertibleSheaf.pullback_obj_obj j (InvertibleSheaf.dual L)) ≪≫
    (pback j).mapIso (eqToIso (InvertibleSheaf.dual_obj L)) ≪≫
    flfDualCompare j ((InvertibleSheaf.toFiniteLocallyFree _).obj L))

/-- The identification of the pulled back tautological line with the dual of the pulled back
twisting sheaf. -/
local notation "dBof" e:max O1:max tl:max =>
  (eqToIso (InvertibleSheaf.pullback_obj_obj e tl) ≪≫
    (pback e).mapIso (eqToIso (InvertibleSheaf.dual_obj O1)) ≪≫
    flfDualCompare e ((InvertibleSheaf.toFiniteLocallyFree _).obj O1))

/-- The ideal-sheaf linearization of an invariant effective Cartier divisor
and its pullback along an equivariant morphism, over free schemes. -/
theorem exceptionalNormalLinWM
    {U V : Scheme} {pW : U ⟶ S} {pV : V ⟶ S}
    [ModObj T (Over.mk pW)] [ModObj T (Over.mk pV)]
    [IsLocallyNoetherian U] [IsLocallyNoetherian V]
    {J : U.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (hJinv : J.comap (ModObj.smul (M := T) (X := Over.mk pW)).left =
      J.comap (snd T (Over.mk pW)).left)
    {j : V ⟶ U} (hj : j ≫ pW = pV)
    {tJ : (T ⊗ Over.mk pV).left ⟶ (T ⊗ Over.mk pW).left}
    (ha : (ModObj.smul (M := T) (X := Over.mk pV)).left ≫ j =
      tJ ≫ (ModObj.smul (M := T) (X := Over.mk pW)).left)
    (hq : (snd T (Over.mk pV)).left ≫ j = tJ ≫ (snd T (Over.mk pW)).left)
    (hjF : tJ ≫ (fst T (Over.mk pW)).left = (fst T (Over.mk pV)).left) :
    ∃ (linW : CoherentLinearizationGeneral (G := T) pW hJ.toInvertibleSheaf.obj)
      (linM : CoherentLinearizationGeneral (G := T) pV
        (((InvertibleSheaf.pullback j).obj hJ.toInvertibleSheaf).obj)),
      (linW.pullbackIso.hom ≫
          (pback (snd T (Over.mk pW)).left).map
            (eqToHom hJ.toInvertibleSheaf_obj ≫ J.sheafι) ≫
          (pullbackObjUnitIso (snd T (Over.mk pW)).left).hom =
        (pback (ModObj.smul (M := T) (X := Over.mk pW)).left).map
            (eqToHom hJ.toInvertibleSheaf_obj ≫ J.sheafι) ≫
          (pullbackObjUnitIso (ModObj.smul (M := T) (X := Over.mk pW)).left).hom) ∧
      (linM.pullbackIso.hom =
        (pullbackComp (ModObj.smul (M := T) (X := Over.mk pV)).left j).hom.app
            hJ.toInvertibleSheaf.obj ≫
          (pullbackCongr ha).hom.app hJ.toInvertibleSheaf.obj ≫
          (pullbackComp tJ (ModObj.smul (M := T) (X := Over.mk pW)).left).inv.app
            hJ.toInvertibleSheaf.obj ≫
          (pback tJ).map linW.pullbackIso.hom ≫
          (pullbackComp tJ (snd T (Over.mk pW)).left).hom.app hJ.toInvertibleSheaf.obj ≫
          (pullbackCongr hq.symm).hom.app hJ.toInvertibleSheaf.obj ≫
          (pullbackComp (snd T (Over.mk pV)).left j).inv.app hJ.toInvertibleSheaf.obj) := by
  obtain ⟨linW, hlinW⟩ := @invariantCartierIdealLinearization_compat _ _ _ _ _ _ pW _ J hJ hJinv
  obtain ⟨linM, hlinM⟩ := @hyperplaneLinearization_pullback _ _ _ _ pW _ _ _ pV _ _
    hJ.toInvertibleSheaf linW j hj tJ ha hq.symm hjF
  exact ⟨linW, linM, hlinW, hlinM⟩

/-- The split linearization of the pulled back bundle, over free schemes. -/
theorem exceptionalNormalLinE
    {V Z' : Scheme} {pV : V ⟶ S} [ModObj T (Over.mk pV)]
    {θ : V ⟶ Z'}
    (hbase : (ModObj.smul (M := T) (X := Over.mk pV)).left ≫ θ =
      (snd T (Over.mk pV)).left ≫ θ)
    {N : Z'.Modules}
    (hE : SheafOfModules.IsCoherent ((pback θ).obj (N ⊞ 𝟙_ Z'.Modules))) :
    ∃ linE : CoherentLinearizationGeneral (G := T) pV ((pback θ).obj (N ⊞ 𝟙_ Z'.Modules)),
      ((pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map
          ((pback θ).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z'.Modules)) ≫ linE.pullbackIso.hom =
        ((pullbackComp (ModObj.smul (M := T) (X := Over.mk pV)).left θ) ≪≫
          (pullbackCongr hbase) ≪≫
          (pullbackComp (snd T (Over.mk pV)).left θ).symm).hom.app N ≫
        (pback (snd T (Over.mk pV)).left).map
          ((pback θ).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z'.Modules))) ∧
      ((pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map
          ((pback θ).map (biprod.inr : (𝟙_ Z'.Modules) ⟶ N ⊞ 𝟙_ Z'.Modules)) ≫
        linE.pullbackIso.hom =
        ((pullbackComp (ModObj.smul (M := T) (X := Over.mk pV)).left θ) ≪≫
          (pullbackCongr hbase) ≪≫
          (pullbackComp (snd T (Over.mk pV)).left θ).symm).hom.app (𝟙_ Z'.Modules) ≫
        globalSectionsSmul ((pback (snd T (Over.mk pV)).left).obj
            ((pback θ).obj (𝟙_ Z'.Modules)))
          ((fst T (Over.mk pV)).left.appTop
            ((eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of
                  (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv
                (MonoidAlgebra.single
                  (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1 : ℤ))) (1 : ℂ))))) ≫
        (pback (snd T (Over.mk pV)).left).map
          ((pback θ).map (biprod.inr : (𝟙_ Z'.Modules) ⟶ N ⊞ 𝟙_ Z'.Modules))) := by
  exact @splitLinearization _ pV _ _ θ hbase _ hE

/-- Transport of a linearization along an isomorphism, with the intertwining
equation, over free schemes. -/
theorem exceptionalNormalLinA
    {V : Scheme} {pV : V ⟶ S} [ModObj T (Over.mk pV)]
    {M A : InvertibleSheaf V} {iso : M.obj ≅ A.obj}
    (linM : CoherentLinearizationGeneral (G := T) pV M.obj) :
    ∃ linA : CoherentLinearizationGeneral (G := T) pV A.obj,
      (pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map iso.hom ≫
          linA.pullbackIso.hom =
        linM.pullbackIso.hom ≫ (pback (snd T (Over.mk pV)).left).map iso.hom := by
  obtain ⟨linA, hlinA⟩ := CoherentLinearizationGeneral.exists_transport pV linM iso
  refine ⟨linA, ?_⟩
  rw [hlinA]
  rw [reassoc_of% (show (pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map iso.hom ≫
      (pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map iso.inv = 𝟙 _ from by
    rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id])]

/-- The dual linearizations and the conjugated dual isomorphism, over free
schemes: transport of the dual linearizations along the dual identifications
and the resulting intertwining isomorphism. -/
theorem exceptionalNormalLinKB
    {V : Scheme} {pV : V ⟶ S} [ModObj T (Over.mk pV)] [IsLocallyNoetherian V]
    {M A : InvertibleSheaf V}
    {linM : CoherentLinearizationGeneral (G := T) pV M.obj}
    {linA : CoherentLinearizationGeneral (G := T) pV A.obj}
    {K B : V.Modules}
    {dK : K ≅ SheafOfModules.dual M.obj} {dB : B ≅ SheafOfModules.dual A.obj}
    {iso : M.obj ≅ A.obj}
    (hiso : (pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map iso.hom ≫
        linA.pullbackIso.hom =
      linM.pullbackIso.hom ≫ (pback (snd T (Over.mk pV)).left).map iso.hom) :
    ∃ (linK : CoherentLinearizationGeneral (G := T) pV K)
      (linB : CoherentLinearizationGeneral (G := T) pV B),
      (((pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map dK.hom ≫
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj
              (ModObj.smul (M := T) (X := Over.mk pV)).left
              ((InvertibleSheaf.toFiniteLocallyFree V).obj M).dual).symm ≪≫
            (Scheme.Modules.isFiniteLocallyFree (T ⊗ Over.mk pV).left).ι.mapIso
              (FiniteLocallyFreeSheaf.pullbackDualIso
                (ModObj.smul (M := T) (X := Over.mk pV)).left
                ((InvertibleSheaf.toFiniteLocallyFree V).obj M)) ≪≫
            eqToIso (congrArg SheafOfModules.dual
              (FiniteLocallyFreeSheaf.pullback_obj_obj
                (ModObj.smul (M := T) (X := Over.mk pV)).left
                ((InvertibleSheaf.toFiniteLocallyFree V).obj M)))).hom) ≫
        dualMap[linM.pullbackIso.inv, (T ⊗ Over.mk pV).left] =
      linK.pullbackIso.hom ≫ (pback (snd T (Over.mk pV)).left).map dK.hom ≫
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd T (Over.mk pV)).left
            ((InvertibleSheaf.toFiniteLocallyFree V).obj M).dual).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree (T ⊗ Over.mk pV).left).ι.mapIso
            (FiniteLocallyFreeSheaf.pullbackDualIso (snd T (Over.mk pV)).left
              ((InvertibleSheaf.toFiniteLocallyFree V).obj M)) ≪≫
          eqToIso (congrArg SheafOfModules.dual
            (FiniteLocallyFreeSheaf.pullback_obj_obj (snd T (Over.mk pV)).left
              ((InvertibleSheaf.toFiniteLocallyFree V).obj M)))).hom) ∧
      (((pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map dB.hom ≫
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj
              (ModObj.smul (M := T) (X := Over.mk pV)).left
              ((InvertibleSheaf.toFiniteLocallyFree V).obj A).dual).symm ≪≫
            (Scheme.Modules.isFiniteLocallyFree (T ⊗ Over.mk pV).left).ι.mapIso
              (FiniteLocallyFreeSheaf.pullbackDualIso
                (ModObj.smul (M := T) (X := Over.mk pV)).left
                ((InvertibleSheaf.toFiniteLocallyFree V).obj A)) ≪≫
            eqToIso (congrArg SheafOfModules.dual
              (FiniteLocallyFreeSheaf.pullback_obj_obj
                (ModObj.smul (M := T) (X := Over.mk pV)).left
                ((InvertibleSheaf.toFiniteLocallyFree V).obj A)))).hom) ≫
        dualMap[linA.pullbackIso.inv, (T ⊗ Over.mk pV).left] =
      linB.pullbackIso.hom ≫ (pback (snd T (Over.mk pV)).left).map dB.hom ≫
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd T (Over.mk pV)).left
            ((InvertibleSheaf.toFiniteLocallyFree V).obj A).dual).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree (T ⊗ Over.mk pV).left).ι.mapIso
            (FiniteLocallyFreeSheaf.pullbackDualIso (snd T (Over.mk pV)).left
              ((InvertibleSheaf.toFiniteLocallyFree V).obj A)) ≪≫
          eqToIso (congrArg SheafOfModules.dual
            (FiniteLocallyFreeSheaf.pullback_obj_obj (snd T (Over.mk pV)).left
              ((InvertibleSheaf.toFiniteLocallyFree V).obj A)))).hom) ∧
      IsIso (dK.hom ≫ dualMap[iso.inv, V] ≫ dB.inv) ∧
      ((pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map
          (dK.hom ≫ dualMap[iso.inv, V] ≫ dB.inv) ≫ linB.pullbackIso.hom =
        linK.pullbackIso.hom ≫
          (pback (snd T (Over.mk pV)).left).map (dK.hom ≫ dualMap[iso.inv, V] ≫ dB.inv)) := by
  obtain ⟨linK, hlinK⟩ := dualLinearizationTransport pV M linM dK
  obtain ⟨linB, hlinB⟩ := dualLinearizationTransport pV A linA dB
  obtain ⟨hisoN, hisoN'⟩ := dualIsoN_equivariant pV M A linM linA dK dB linK linB hlinK hlinB
    iso hiso
  exact ⟨linK, linB, hlinK, hlinB, hisoN, hisoN'⟩

/-- The `N`-summand intertwining equation of the split linearization in
direct-composite comparison form, from its transposed-comparison form. -/
theorem exceptionalNormalSplitN
    {V Z' : Scheme} {pV : V ⟶ S} [ModObj T (Over.mk pV)]
    {θ : V ⟶ Z'}
    (hbase : (ModObj.smul (M := T) (X := Over.mk pV)).left ≫ θ =
      (snd T (Over.mk pV)).left ≫ θ)
    {N : Z'.Modules}
    {linE : CoherentLinearizationGeneral (G := T) pV ((pback θ).obj (N ⊞ 𝟙_ Z'.Modules))}
    (h : (pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map
        ((pback θ).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z'.Modules)) ≫ linE.pullbackIso.hom =
      ((pullbackComp (ModObj.smul (M := T) (X := Over.mk pV)).left θ) ≪≫
        (pullbackCongr hbase) ≪≫
        (pullbackComp (snd T (Over.mk pV)).left θ).symm).hom.app N ≫
        (pback (snd T (Over.mk pV)).left).map
          ((pback θ).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z'.Modules))) :
    (pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map
        ((pback θ).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z'.Modules)) ≫ linE.pullbackIso.hom =
      ((pullbackComp (ModObj.smul (M := T) (X := Over.mk pV)).left θ).hom.app N ≫
        (pullbackCongr hbase).hom.app N ≫
        (pullbackComp (snd T (Over.mk pV)).left θ).inv.app N) ≫
        (pback (snd T (Over.mk pV)).left).map
          ((pback θ).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z'.Modules)) := by
  exact h

/-- The unit-summand intertwining equation of the split linearization in
direct-composite comparison form, from its transposed-comparison form. -/
theorem exceptionalNormalSplitO
    {V Z' : Scheme} {pV : V ⟶ S} [ModObj T (Over.mk pV)]
    {θ : V ⟶ Z'}
    (hbase : (ModObj.smul (M := T) (X := Over.mk pV)).left ≫ θ =
      (snd T (Over.mk pV)).left ≫ θ)
    {N : Z'.Modules}
    {w : Γ((T ⊗ Over.mk pV).left, ⊤)}
    {linE : CoherentLinearizationGeneral (G := T) pV ((pback θ).obj (N ⊞ 𝟙_ Z'.Modules))}
    (h : (pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map
        ((pback θ).map (biprod.inr : (𝟙_ Z'.Modules) ⟶ N ⊞ 𝟙_ Z'.Modules)) ≫
        linE.pullbackIso.hom =
      ((pullbackComp (ModObj.smul (M := T) (X := Over.mk pV)).left θ) ≪≫
        (pullbackCongr hbase) ≪≫
        (pullbackComp (snd T (Over.mk pV)).left θ).symm).hom.app (𝟙_ Z'.Modules) ≫
        globalSectionsSmul ((pback (snd T (Over.mk pV)).left).obj
          ((pback θ).obj (𝟙_ Z'.Modules))) w ≫
        (pback (snd T (Over.mk pV)).left).map
          ((pback θ).map (biprod.inr : (𝟙_ Z'.Modules) ⟶ N ⊞ 𝟙_ Z'.Modules))) :
    (pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map
        ((pback θ).map (biprod.inr : (𝟙_ Z'.Modules) ⟶ N ⊞ 𝟙_ Z'.Modules)) ≫
        linE.pullbackIso.hom =
      ((pullbackComp (ModObj.smul (M := T) (X := Over.mk pV)).left θ).hom.app
          (𝟙_ Z'.Modules) ≫
        (pullbackCongr hbase).hom.app (𝟙_ Z'.Modules) ≫
        (pullbackComp (snd T (Over.mk pV)).left θ).inv.app (𝟙_ Z'.Modules)) ≫
        globalSectionsSmul ((pback (snd T (Over.mk pV)).left).obj
          ((pback θ).obj (𝟙_ Z'.Modules))) w ≫
        (pback (snd T (Over.mk pV)).left).map
          ((pback θ).map (biprod.inr : (𝟙_ Z'.Modules) ⟶ N ⊞ 𝟙_ Z'.Modules)) := by
  exact h

/-- The ideal linearization and its restriction, with named witnesses. -/
theorem exceptionalNormalLinWMOf
    {U V : Scheme} {pW : U ⟶ S} {pV : V ⟶ S}
    [ModObj T (Over.mk pW)] [ModObj T (Over.mk pV)]
    [IsLocallyNoetherian U] [IsLocallyNoetherian V]
    {J : U.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (hJinv : J.comap (ModObj.smul (M := T) (X := Over.mk pW)).left =
      J.comap (snd T (Over.mk pW)).left)
    {j : V ⟶ U} (hj : j ≫ pW = pV)
    {tJ : (T ⊗ Over.mk pV).left ⟶ (T ⊗ Over.mk pW).left}
    (ha : (ModObj.smul (M := T) (X := Over.mk pV)).left ≫ j =
      tJ ≫ (ModObj.smul (M := T) (X := Over.mk pW)).left)
    (hq : (snd T (Over.mk pV)).left ≫ j = tJ ≫ (snd T (Over.mk pW)).left)
    (hjF : tJ ≫ (fst T (Over.mk pW)).left = (fst T (Over.mk pV)).left) :
    ∃ (linW : CoherentLinearizationGeneral (G := T) pW hJ.toInvertibleSheaf.obj)
      (linM : CoherentLinearizationGeneral (G := T) pV
        (((InvertibleSheaf.pullback j).obj hJ.toInvertibleSheaf).obj)),
      (linW.pullbackIso.hom ≫
          (pback (snd T (Over.mk pW)).left).map
            (eqToHom hJ.toInvertibleSheaf_obj ≫ J.sheafι) ≫
          (pullbackObjUnitIso (snd T (Over.mk pW)).left).hom =
        (pback (ModObj.smul (M := T) (X := Over.mk pW)).left).map
            (eqToHom hJ.toInvertibleSheaf_obj ≫ J.sheafι) ≫
          (pullbackObjUnitIso (ModObj.smul (M := T) (X := Over.mk pW)).left).hom) ∧
      (linM.pullbackIso.hom =
        (pullbackComp (ModObj.smul (M := T) (X := Over.mk pV)).left j).hom.app
            hJ.toInvertibleSheaf.obj ≫
          (pullbackCongr ha).hom.app hJ.toInvertibleSheaf.obj ≫
          (pullbackComp tJ (ModObj.smul (M := T) (X := Over.mk pW)).left).inv.app
            hJ.toInvertibleSheaf.obj ≫
          (pback tJ).map linW.pullbackIso.hom ≫
          (pullbackComp tJ (snd T (Over.mk pW)).left).hom.app hJ.toInvertibleSheaf.obj ≫
          (pullbackCongr hq.symm).hom.app hJ.toInvertibleSheaf.obj ≫
          (pullbackComp (snd T (Over.mk pV)).left j).inv.app hJ.toInvertibleSheaf.obj) := by
  obtain ⟨linW, linM, hlinW, hlinM⟩ := @exceptionalNormalLinWM _ _ _ _ _ _ _ _ _ hJ hJinv j hj tJ ha hq hjF
  exact ⟨linW, linM, hlinW, hlinM⟩

/-- All the linearizations on the exceptional divisor with their equations, over free
schemes. -/
theorem exceptionalNormalData
    {X : Over S} {Z0 I0 U V : Scheme.{0}}
    (ζ : Z0 ⟶ X.left) [IsClosedImmersion ζ]
    (i : I0 ⟶ (X ⊗ P1).left) [IsClosedImmersion i]
    (eZ : I0 ⟶ Z0) (fZ : Z0 ⟶ S)
    {pW : U ⟶ S} {pV : V ⟶ S}
    [instW : ModObj T (Over.mk pW)] [instV : ModObj T (Over.mk pV)]
    [IsLocallyNoetherian U] [IsLocallyNoetherian V]
    (j : V ⟶ U) [IsClosedImmersion j] (hj : j ≫ pW = pV)
    {tJ : (T ⊗ Over.mk pV).left ⟶ (T ⊗ Over.mk pW).left}
    (htJ : (T ◁ Over.homMk (U := Over.mk pV) (V := Over.mk pW) j hj).left = tJ)
    (ha : (ModObj.smul (M := T) (X := Over.mk pV)).left ≫ j =
      tJ ≫ (ModObj.smul (M := T) (X := Over.mk pW)).left)
    (hq : (snd T (Over.mk pV)).left ≫ j = tJ ≫ (snd T (Over.mk pW)).left)
    (bl : U ⟶ (X ⊗ P1).left)
    (ψ : Over.mk pW ⟶ P1)
    (hψl : ψ.left = bl ≫ (snd X P1).left)
    (hψ : (ModObj.smul (M := T) (X := Over.mk pW)).left ≫ ψ.left =
      (T ◁ ψ).left ≫ (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul.left)
    (hβ : (ModObj.smul (M := T) (X := Over.mk pW)).left ≫ bl ≫ (fst X P1).left =
      (snd T (Over.mk pW)).left ≫ bl ≫ (fst X P1).left)
    (πC : V ⟶ I0)
    (sq : IsPullback j πC bl i)
    (hx : i ≫ (fst X P1).left = eZ ≫ ζ)
    (ht : i ≫ (snd X P1).left = (eZ ≫ fZ) ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left)
    {N : Z0.Modules}
    (hE : Scheme.Modules.isFiniteLocallyFree Z0 (N ⊞ 𝟙_ Z0.Modules))
    (m : ζ.conormal.obj ≅ SheafOfModules.dual N)
    (split : (pback eZ).obj (SheafOfModules.dual (N ⊞ 𝟙_ Z0.Modules : Z0.Modules)) ⟶ i.conormal.obj)
    (hsplit1 : (pback eZ).map (m.hom ≫ dm[(biprod.fst : (N ⊞ 𝟙_ Z0.Modules : Z0.Modules) ⟶ N)]) ≫ split =
      Stack.conormalSquareMap hx)
    (e : V ⟶ Scheme.Modules.projectiveBundle (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)
    (hp : e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj = πC ≫ eZ)
    (hbase : (ModObj.smul (M := T) (X := Over.mk pV)).left ≫ (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj) =
      (snd T (Over.mk pV)).left ≫ (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj))
    {J : U.IdealSheafData} (hJ : J.IsEffectiveCartier) (hJker : j.ker = J)
    (hJinv : J.comap (ModObj.smul (M := T) (X := Over.mk pW)).left =
      J.comap (snd T (Over.mk pW)).left)
    (iso : ((InvertibleSheaf.pullback j).obj hJ.toInvertibleSheaf).obj ≅ ((InvertibleSheaf.pullback e).obj (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj)
    (hrees : ((pc πC eZ).inv.app _ ≫ (pback πC).map split ≫
        Stack.conormalCartesianMap sq ≫ j.conormalObjIsoPullbackKer.hom ≫
          (pback j).map (eqToHom ((congrArg Scheme.IdealSheafData.sheaf hJker).trans
            hJ.toInvertibleSheaf_obj.symm))) ≫ iso.hom =
      (Scheme.Modules.pullbackCongr hp.symm).hom.app _ ≫ (pc e _).inv.app _ ≫
        (pback e).map (Stack.schemeDegreeOneQuotient (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))
    (hN : Scheme.Modules.isFiniteLocallyFree Z0 N)
    (htime : (let x0 := MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)
      let x1 := MvPolynomial.X (R := ULift.{0} ℤ) (1 : Fin 2)
      let h0 := MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)
      let h1 := MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (1 : Fin 2)
      let R0 := CommRingCat.of (HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) x0)
      let ι0 := Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) x0 h0
        Nat.zero_lt_one
      let P0 := pullback (terminal.from S) (terminal.from (Spec R0))
      let b0 : P0 ⟶ Spec R0 := pullback.snd _ _
      let a0 : P0 ⟶ (P1).left :=
        pullback.lift (pullback.fst _ _) (b0 ≫ ι0) (terminal.hom_ext _ _)
      let t := b0.appTop ((Scheme.ΓSpecIso R0).inv
        (HomogeneousLocalization.Away.mk
          (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) h0 1 x1 h1))
      ∃ (z0 : S ⟶ P0) (hz0cl : IsClosedImmersion z0)
        (hz0 : z0 ≫ a0 = (scalingActionEndpoint (B := S) (0 : Fin 2)).left)
        (hm : t ∈ z0.ker.sections ⊤),
        letI := hz0cl
        ∃ (u0 : 𝟙_ (Scheme.Modules S) ⟶ z0.conormal.obj),
        u0.app ⊤ (1 : Γ(S, ⊤)) =
          Scheme.Modules.Hom.app z0.conormalObjIsoPullbackKer.inv ⊤
            (z0.pullbackSectionsLE z0.ker.sheaf ⊤ ⊤ le_top (z0.ker.sectionMk t hm)) ∧
        ∃ (hzcl : IsClosedImmersion (scalingActionEndpoint (B := S) (0 : Fin 2)).left),
          letI := hzcl
          ∃ (u : 𝟙_ (Scheme.Modules S) ⟶
              (Scheme.Hom.conormal (scalingActionEndpoint (B := S) (0 : Fin 2)).left).obj),
          (u ≫ (Scheme.Modules.pullbackId S).inv.app _ ≫ Stack.conormalSquareMap
              (i := (scalingActionEndpoint (B := S) (0 : Fin 2)).left) (i' := z0) (q := a0)
              (h := 𝟙 S) (hz0.trans (Category.id_comp _).symm) = u0) ∧
          (pback eZ).map (dm[(biprod.snd : (N ⊞ 𝟙_ Z0.Modules : Z0.Modules) ⟶ 𝟙_ Z0.Modules)]) ≫ split =
            (pback eZ).map ((λ_ (SheafOfModules.dual (𝟙_ Z0.Modules))).inv ≫
              (CategoryTheory.ihom.ev (𝟙_ Z0.Modules)).app (𝟙_ Z0.Modules)) ≫
            (Scheme.Modules.pullbackObjUnitIso eZ).hom ≫
            (Scheme.Modules.pullbackObjUnitIso (eZ ≫ fZ)).inv ≫
            (pback (eZ ≫ fZ)).map u ≫ Stack.conormalSquareMap ht)) :
    ∃ (linW : CoherentLinearizationGeneral (G := T) pW hJ.toInvertibleSheaf.obj)
      (linM : CoherentLinearizationGeneral (G := T) pV ((InvertibleSheaf.pullback j).obj hJ.toInvertibleSheaf).obj)
      (linA : CoherentLinearizationGeneral (G := T) pV ((InvertibleSheaf.pullback e).obj (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj)
      (linB : CoherentLinearizationGeneral (G := T) pV
        ((InvertibleSheaf.pullback e).obj (Stack.schemeTautologicalLine (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj)
      (linK : CoherentLinearizationGeneral (G := T) pV ((InvertibleSheaf.pullback j).obj (InvertibleSheaf.dual hJ.toInvertibleSheaf)).obj)
      (linE : CoherentLinearizationGeneral (G := T) pV
        ((pback (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).obj (N ⊞ 𝟙_ Z0.Modules))),
      (linW.pullbackIso.hom ≫
          (pback (snd T (Over.mk pW)).left).map
            (eqToHom hJ.toInvertibleSheaf_obj ≫ J.sheafι) ≫
          (pullbackObjUnitIso (snd T (Over.mk pW)).left).hom =
        (pback (ModObj.smul (M := T) (X := Over.mk pW)).left).map
            (eqToHom hJ.toInvertibleSheaf_obj ≫ J.sheafι) ≫
          (pullbackObjUnitIso (ModObj.smul (M := T) (X := Over.mk pW)).left).hom) ∧
      (linM.pullbackIso.hom =
        (pullbackComp (ModObj.smul (M := T) (X := Over.mk pV)).left j).hom.app
            hJ.toInvertibleSheaf.obj ≫
          (pullbackCongr ha).hom.app hJ.toInvertibleSheaf.obj ≫
          (pullbackComp tJ (ModObj.smul (M := T) (X := Over.mk pW)).left).inv.app
            hJ.toInvertibleSheaf.obj ≫
          (pback tJ).map linW.pullbackIso.hom ≫
          (pullbackComp tJ (snd T (Over.mk pW)).left).hom.app hJ.toInvertibleSheaf.obj ≫
          (pullbackCongr hq.symm).hom.app hJ.toInvertibleSheaf.obj ≫
          (pullbackComp (snd T (Over.mk pV)).left j).inv.app hJ.toInvertibleSheaf.obj) ∧
      ((pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map
        (eqToHom (InvertibleSheaf.pullback_obj_obj e (Stack.schemeTautologicalLine
            (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) ≫
          (pback e).map (Stack.schemeTautologicalIncl (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)) ≫ (pc e _).hom.app _) ≫
        linE.pullbackIso.hom =
      linB.pullbackIso.hom ≫ (pback (snd T (Over.mk pV)).left).map
        (eqToHom (InvertibleSheaf.pullback_obj_obj e (Stack.schemeTautologicalLine
            (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) ≫
          (pback e).map (Stack.schemeTautologicalIncl (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)) ≫ (pc e _).hom.app _)) ∧
      ((pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map
        ((pback (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z0.Modules)) ≫ linE.pullbackIso.hom =
      ((pullbackComp (ModObj.smul (M := T) (X := Over.mk pV)).left (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).hom.app N ≫
        (pullbackCongr hbase).hom.app N ≫
        (pullbackComp (snd T (Over.mk pV)).left (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).inv.app N) ≫
        (pback (snd T (Over.mk pV)).left).map
          ((pback (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z0.Modules))) ∧
      ((pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map
        ((pback (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map (biprod.inr : (𝟙_ Z0.Modules) ⟶ N ⊞ 𝟙_ Z0.Modules)) ≫
        linE.pullbackIso.hom =
      ((pullbackComp (ModObj.smul (M := T) (X := Over.mk pV)).left (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).hom.app
          (𝟙_ Z0.Modules) ≫
        (pullbackCongr hbase).hom.app (𝟙_ Z0.Modules) ≫
        (pullbackComp (snd T (Over.mk pV)).left (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).inv.app (𝟙_ Z0.Modules)) ≫
        globalSectionsSmul ((pback (snd T (Over.mk pV)).left).obj
          ((pback (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).obj (𝟙_ Z0.Modules))) ((fst T (Over.mk pV)).left.appTop
            ((eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of
                  (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv
                (MonoidAlgebra.single
                  (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1 : ℤ))) (1 : ℂ))))) ≫
        (pback (snd T (Over.mk pV)).left).map
          ((pback (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map (biprod.inr : (𝟙_ Z0.Modules) ⟶ N ⊞ 𝟙_ Z0.Modules))) ∧
      ((pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map iso.hom ≫
          linA.pullbackIso.hom =
        linM.pullbackIso.hom ≫ (pback (snd T (Over.mk pV)).left).map iso.hom) ∧
      (((pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map (dKof j hJ.toInvertibleSheaf).hom ≫
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj
              (ModObj.smul (M := T) (X := Over.mk pV)).left
              ((InvertibleSheaf.toFiniteLocallyFree V).obj ((InvertibleSheaf.pullback j).obj hJ.toInvertibleSheaf)).dual).symm ≪≫
            (Scheme.Modules.isFiniteLocallyFree (T ⊗ Over.mk pV).left).ι.mapIso
              (FiniteLocallyFreeSheaf.pullbackDualIso
                (ModObj.smul (M := T) (X := Over.mk pV)).left
                ((InvertibleSheaf.toFiniteLocallyFree V).obj ((InvertibleSheaf.pullback j).obj hJ.toInvertibleSheaf))) ≪≫
            eqToIso (congrArg SheafOfModules.dual
              (FiniteLocallyFreeSheaf.pullback_obj_obj
                (ModObj.smul (M := T) (X := Over.mk pV)).left
                ((InvertibleSheaf.toFiniteLocallyFree V).obj ((InvertibleSheaf.pullback j).obj hJ.toInvertibleSheaf))))).hom) ≫
        dualMap[linM.pullbackIso.inv, (T ⊗ Over.mk pV).left] =
      linK.pullbackIso.hom ≫ (pback (snd T (Over.mk pV)).left).map (dKof j hJ.toInvertibleSheaf).hom ≫
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd T (Over.mk pV)).left
            ((InvertibleSheaf.toFiniteLocallyFree V).obj ((InvertibleSheaf.pullback j).obj hJ.toInvertibleSheaf)).dual).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree (T ⊗ Over.mk pV).left).ι.mapIso
            (FiniteLocallyFreeSheaf.pullbackDualIso (snd T (Over.mk pV)).left
              ((InvertibleSheaf.toFiniteLocallyFree V).obj ((InvertibleSheaf.pullback j).obj hJ.toInvertibleSheaf))) ≪≫
          eqToIso (congrArg SheafOfModules.dual
            (FiniteLocallyFreeSheaf.pullback_obj_obj (snd T (Over.mk pV)).left
              ((InvertibleSheaf.toFiniteLocallyFree V).obj ((InvertibleSheaf.pullback j).obj hJ.toInvertibleSheaf))))).hom) ∧
      (((pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map (dBof e (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))) (Stack.schemeTautologicalLine (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).hom ≫
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj
              (ModObj.smul (M := T) (X := Over.mk pV)).left
              ((InvertibleSheaf.toFiniteLocallyFree V).obj ((InvertibleSheaf.pullback e).obj (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))))).dual).symm ≪≫
            (Scheme.Modules.isFiniteLocallyFree (T ⊗ Over.mk pV).left).ι.mapIso
              (FiniteLocallyFreeSheaf.pullbackDualIso
                (ModObj.smul (M := T) (X := Over.mk pV)).left
                ((InvertibleSheaf.toFiniteLocallyFree V).obj ((InvertibleSheaf.pullback e).obj (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))))) ≪≫
            eqToIso (congrArg SheafOfModules.dual
              (FiniteLocallyFreeSheaf.pullback_obj_obj
                (ModObj.smul (M := T) (X := Over.mk pV)).left
                ((InvertibleSheaf.toFiniteLocallyFree V).obj ((InvertibleSheaf.pullback e).obj (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))))))).hom) ≫
        dualMap[linA.pullbackIso.inv, (T ⊗ Over.mk pV).left] =
      linB.pullbackIso.hom ≫ (pback (snd T (Over.mk pV)).left).map (dBof e (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))) (Stack.schemeTautologicalLine (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).hom ≫
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd T (Over.mk pV)).left
            ((InvertibleSheaf.toFiniteLocallyFree V).obj ((InvertibleSheaf.pullback e).obj (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))))).dual).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree (T ⊗ Over.mk pV).left).ι.mapIso
            (FiniteLocallyFreeSheaf.pullbackDualIso (snd T (Over.mk pV)).left
              ((InvertibleSheaf.toFiniteLocallyFree V).obj ((InvertibleSheaf.pullback e).obj (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))))) ≪≫
          eqToIso (congrArg SheafOfModules.dual
            (FiniteLocallyFreeSheaf.pullback_obj_obj (snd T (Over.mk pV)).left
              ((InvertibleSheaf.toFiniteLocallyFree V).obj ((InvertibleSheaf.pullback e).obj (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))))))).hom) ∧
      IsIso ((dKof j hJ.toInvertibleSheaf).hom ≫ dualMap[iso.inv, V] ≫ (dBof e (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))) (Stack.schemeTautologicalLine (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).inv) ∧
      ((pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map
          ((dKof j hJ.toInvertibleSheaf).hom ≫ dualMap[iso.inv, V] ≫ (dBof e (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))) (Stack.schemeTautologicalLine (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).inv) ≫ linB.pullbackIso.hom =
        linK.pullbackIso.hom ≫
          (pback (snd T (Over.mk pV)).left).map ((dKof j hJ.toInvertibleSheaf).hom ≫ dualMap[iso.inv, V] ≫ (dBof e (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))) (Stack.schemeTautologicalLine (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).inv)) := by
  have hjF : tJ ≫ (fst T (Over.mk pW)).left = (fst T (Over.mk pV)).left := by
    subst htJ
    have h := congrArg CommaMorphism.left
      (whiskerLeft_fst T (Over.homMk (U := Over.mk pV) (V := Over.mk pW) j hj))
    simp only [Over.comp_left] at h
    exact h
  obtain ⟨linW, linM, hlinW, hlinM⟩ := @exceptionalNormalLinWMOf _ _ pW pV instW instV _ _
    _ hJ hJinv j hj tJ ha hq hjF
  have hEcoh : SheafOfModules.IsCoherent ((pback (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).obj
      (N ⊞ 𝟙_ Z0.Modules : Z0.Modules)) := by
    have hFLF : Scheme.Modules.isFiniteLocallyFree V ((pback (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).obj
        (N ⊞ 𝟙_ Z0.Modules : Z0.Modules)) := by
      rw [← FiniteLocallyFreeSheaf.pullback_obj_obj (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj) ⟨_, hE⟩]
      exact ((FiniteLocallyFreeSheaf.pullback (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).obj ⟨_, hE⟩).property
    haveI := hFLF
    haveI : ((pback (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).obj (N ⊞ 𝟙_ Z0.Modules : Z0.Modules)).IsQuasicoherent :=
      FiniteLocallyFreeSheaf.pullback_obj_obj (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj) ⟨_, hE⟩ ▸ inferInstance
    haveI : ((pback (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).obj (N ⊞ 𝟙_ Z0.Modules : Z0.Modules)).IsFiniteType :=
      FiniteLocallyFreeSheaf.pullback_obj_obj (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj) ⟨_, hE⟩ ▸ inferInstance
    exact qc_finite_type_is_coherent_module _
  obtain ⟨linE, hlinEN, hlinEO⟩ := @exceptionalNormalLinE _ _ pV instV (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj) hbase N hEcoh
  obtain ⟨linA, hiso⟩ := @exceptionalNormalLinA _ pV instV ((InvertibleSheaf.pullback j).obj hJ.toInvertibleSheaf) ((InvertibleSheaf.pullback e).obj (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) iso linM
  obtain ⟨linK, linB, hlinK, hlinB, hisoN1, hisoN2⟩ :=
    @exceptionalNormalLinKB _ pV instV _ ((InvertibleSheaf.pullback j).obj hJ.toInvertibleSheaf) ((InvertibleSheaf.pullback e).obj (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) linM linA _ _
      (dKof j hJ.toInvertibleSheaf) (dBof e (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))) (Stack.schemeTautologicalLine (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) iso hiso
  have hdB : (dBof e (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))) (Stack.schemeTautologicalLine (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj e (Stack.schemeTautologicalLine (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) ≫
        (pback e).map (eqToHom (InvertibleSheaf.dual_obj (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))))) ≫
        (flfDualCompare e ((InvertibleSheaf.toFiniteLocallyFree _).obj (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))))).hom := by
    rfl
  have hIncl := exceptionalNormalInclusion (X := X) (pW := pW) (pV := pV) (N := N)
    (instW := instW) (instV := instV) (tJ := tJ)
    ζ i eZ fZ j hj htJ ha hq bl ψ hψl hψ hβ πC sq hx ht hE m split hsplit1 e hp hbase hJ hJker
    linW hlinW linM hlinM iso hrees linA hiso hN linB (dBof e (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))) (Stack.schemeTautologicalLine (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) hdB hlinB linE
    (exceptionalNormalSplitN hbase hlinEN) htime (exceptionalNormalSplitO hbase hlinEO)
  exact ⟨linW, linM, linA, linB, linK, linE, hlinW, hlinM, hIncl,
    exceptionalNormalSplitN hbase hlinEN, exceptionalNormalSplitO hbase hlinEO, hiso,
    hlinK, hlinB, hisoN1, hisoN2⟩

end HodgeAtoms
