module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coefficients
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.oriented_generator_coefficient_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.oriented_generator_identification_pair_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.oriented_generator_identification_delta
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.oriented_generator_identification_sphere
import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.Singular.ReducedRelative
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
import TauCeti.AlgebraicTopology.Singular.Reduced

public section

namespace HodgeAtoms

open CategoryTheory Module Metric TauCeti

/-- Coefficient transport in homology along `Int.castRingHom ℂ` sends the raw oriented
local generator of `H₂(ℂ, ℂ ∖ {0}; ℤ)` selected by `Complex.basisOneI.orientation` to
the complex-oriented generator selected by the same orientation. -/
@[blueprint "oriented_generator_coefficient_transport"]
theorem orientedGeneratorCoefficientTransport :
    ((((HomologicalComplex.homologyMap
        (SSetPair.restrictScalarsChainMap (Int.castRingHom ℂ)
          (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ))
          (TopPair.toSSetPair.obj (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))))) (1 + 1)) ≫
      ((((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularChainComplex
          (ModuleCat.of ℂ ℂ)).sc (1 + 1)).mapHomologyIso
        (ModuleCat.restrictScalars (Int.castRingHom ℂ))).hom)
      (Orientation.localOrientation Complex.basisOneI.orientation
        Complex.finrank_real_complex).val)) =
      (Complex.basisOneI.orientation.localHomologyIso (ModuleCat.of ℂ ℂ)
        Complex.finrank_real_complex).inv.hom 1 := by
  let P : TopPair := TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  let g : ModuleCat.of ℤ (ULift ℤ) ⟶
      (ModuleCat.restrictScalars f).obj (ModuleCat.of ℂ ℂ) :=
    ModuleCat.uliftUnitToRestrictScalars f
  let F := ModuleCat.restrictScalars f
  let R : ModuleCat ℂ := ModuleCat.of ℂ ℂ
  let ω := Complex.basisOneI.orientation
  have hω : Module.finrank ℝ ℂ = 1 + 1 := Complex.finrank_real_complex
  let transport :
      P.singularHomology (ModuleCat.of ℤ (ULift ℤ)) (1 + 1) ⟶
        F.obj (P.singularHomology R (1 + 1)) :=
    HomologicalComplex.homologyMap
        (SSetPair.restrictScalarsChainMap f g (TopPair.toSSetPair.obj P)) (1 + 1) ≫
      (((P.singularChainComplex R).sc (1 + 1)).mapHomologyIso F).hom
  let J := descendedObjCompHomologyMap (F := F) (R := R) P (1 + 1)
  have hfactor : transport = P.singularHomologyCoefficientMap g (1 + 1) ≫ J :=
    restrictScalarsHomologyMap_eq_coefficientMap_descendedObjCompHomologyMap
      (f := f) (g := g) P (1 + 1)
  have hnat :
      (Orientation.localHomologyIso (ModuleCat.of ℤ (ULift ℤ)) ω hω).inv ≫
          P.singularHomologyCoefficientMap g (1 + 1) =
        g ≫ (Orientation.localHomologyIso (F.obj R) ω hω).inv :=
    Orientation.localHomologyIso_inv_coefficient_naturality (R := ModuleCat.of ℤ (ULift ℤ))
      (R' := F.obj R) g ω hω
  -- Hom-form of the intertwining; invert to get the inv-form used below.
  have hintertwine_hom :
      J ≫ F.map (Orientation.localHomologyIso R ω hω).hom =
        (Orientation.localHomologyIso (F.obj R) ω hω).hom := by
    -- Read both isos through the same Euclidean chart L.
    let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (ULift (Fin (1 + 1))) :=
      ContinuousLinearEquiv.ofFinrankEq
        (hω.trans (finrank_euclideanSpace_ulift_fin (1 + 1)).symm)
    let e : P ≅ TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (ULift (Fin (1 + 1)))))) :=
      L.complZeroPairIso
    let P' := TopPair.ofSubset
      ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (ULift (Fin (1 + 1))))))
    let J' := descendedObjCompHomologyMap (F := F) (R := R) P' (1 + 1)
    let oL := (Orientation.map (Fin (1 + 1)) L.toLinearEquiv) ω
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (ULift (Fin (1 + 1)))) = 1 + 1 :=
      finrank_euclideanSpace_ulift_fin (1 + 1)
    -- Expand both localHomologyIso through L.
    have hLI_R := Orientation.localHomologyIso_eq R ω hω L
    have hLI_FR := Orientation.localHomologyIso_eq (F.obj R) ω hω L
    -- Pair-map naturality of J along e.
    have hpair :=
      descendedObjCompHomologyMap_singularHomologyMapIso (F := F) (R := R) e (1 + 1)
    -- Oriented chart on the model intertwines under J' (delta + radial + sphere).
    have hchart :
        J' ≫ F.map
            (TauCeti.singularHomologyComplSingletonIsoOfOrientation R
              (OpenPartialHomeomorph.refl _) (OpenPartialHomeomorph.mem_refl_source 0) oL hE).hom =
          (TauCeti.singularHomologyComplSingletonIsoOfOrientation (F.obj R)
            (OpenPartialHomeomorph.refl _) (OpenPartialHomeomorph.mem_refl_source 0) oL hE).hom := by
      let E := EuclideanSpace ℝ (ULift (Fin (1 + 1)))
      let Snd : TopCat := P'.snd
      let Sphere : TopCat := TopCat.of (sphere (0 : E) 1)
      let radial : Snd ⟶ Sphere :=
        TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : E)).toFun
      have hδR : P'.reducedSingularHomologyδ R 1 =
          P'.singularHomologyδ R 2 1 ≫
            ((TauCeti.reducedSingularHomologySuccIso R 0).app Snd).inv := by
        have h := P'.reducedSingularHomologyδ_comp_ι R 1
        have h' : P'.reducedSingularHomologyδ R 1 ≫
            ((TauCeti.reducedSingularHomologySuccIso R 0).app Snd).hom =
            P'.singularHomologyδ R 2 1 := by
          simpa [← TauCeti.reducedSingularHomologySuccIso_hom, Iso.app_hom] using h
        exact (Iso.eq_comp_inv _).mpr h'
      have hδFR : P'.reducedSingularHomologyδ (F.obj R) 1 =
          P'.singularHomologyδ (F.obj R) 2 1 ≫
            ((TauCeti.reducedSingularHomologySuccIso (F.obj R) 0).app Snd).inv := by
        have h := P'.reducedSingularHomologyδ_comp_ι (F.obj R) 1
        have h' : P'.reducedSingularHomologyδ (F.obj R) 1 ≫
            ((TauCeti.reducedSingularHomologySuccIso (F.obj R) 0).app Snd).hom =
            P'.singularHomologyδ (F.obj R) 2 1 := by
          simpa [← TauCeti.reducedSingularHomologySuccIso_hom, Iso.app_hom] using h
        exact (Iso.eq_comp_inv _).mpr h'
      have hrefl_R :=
        TauCeti.singularHomologyComplSingletonIsoOfOrientation_refl_hom (R := R)
          (OpenPartialHomeomorph.mem_refl_source (0 : E)) oL hE
      have hrefl_FR :=
        TauCeti.singularHomologyComplSingletonIsoOfOrientation_refl_hom (R := F.obj R)
          (OpenPartialHomeomorph.mem_refl_source (0 : E)) oL hE
      have hdelta :=
        descendedObjCompHomologyMap_singularHomologyDelta_one (F := F) (R := R) P'
      have hsphere :=
        objCompIso_sphereIsoOfOrientation_hom (F := F) (R := R) oL hE
      -- Bridge δ_red ≫ map_red = δ_ord ≫ map_ord ≫ Succ.inv by canceling Succ.hom on Sphere
      -- (avoids the ill-typed composite δ_ord ≫ Succ.inv.app Snd).
      have hbridge_R :
          P'.reducedSingularHomologyδ R 1 ≫
              (TauCeti.reducedSingularHomologyFunctor R 1).map radial =
            (P'.singularHomologyδ R 2 1 ≫
              (((AlgebraicTopology.singularHomologyFunctor _ 1).obj R).map radial)) ≫
                ((TauCeti.reducedSingularHomologySuccIso R 0).app Sphere).inv := by
        refine (Iso.eq_comp_inv ((TauCeti.reducedSingularHomologySuccIso R 0).app Sphere)).mpr ?_
        have hιnat :
            (TauCeti.reducedSingularHomologyFunctor R 1).map radial ≫
                ((TauCeti.reducedSingularHomologySuccIso R 0).app Sphere).hom =
              ((TauCeti.reducedSingularHomologySuccIso R 0).app Snd).hom ≫
                (((AlgebraicTopology.singularHomologyFunctor _ 1).obj R).map radial) :=
          ((TauCeti.reducedSingularHomologySuccIso R 0).hom.naturality radial)
        have hδι : P'.reducedSingularHomologyδ R 1 ≫
            ((TauCeti.reducedSingularHomologySuccIso R 0).app Snd).hom =
            P'.singularHomologyδ R 2 1 := by
          simpa [← TauCeti.reducedSingularHomologySuccIso_hom, Iso.app_hom] using
            P'.reducedSingularHomologyδ_comp_ι R 1
        calc
          (P'.reducedSingularHomologyδ R 1 ≫
                (TauCeti.reducedSingularHomologyFunctor R 1).map radial) ≫
                ((TauCeti.reducedSingularHomologySuccIso R 0).app Sphere).hom =
              P'.reducedSingularHomologyδ R 1 ≫
                ((TauCeti.reducedSingularHomologyFunctor R 1).map radial ≫
                  ((TauCeti.reducedSingularHomologySuccIso R 0).app Sphere).hom) := by
                simp only [Category.assoc]
          _ = P'.reducedSingularHomologyδ R 1 ≫
                (((TauCeti.reducedSingularHomologySuccIso R 0).app Snd).hom ≫
                  (((AlgebraicTopology.singularHomologyFunctor _ 1).obj R).map radial)) := by
                rw [hιnat]
          _ = (P'.reducedSingularHomologyδ R 1 ≫
                ((TauCeti.reducedSingularHomologySuccIso R 0).app Snd).hom) ≫
                (((AlgebraicTopology.singularHomologyFunctor _ 1).obj R).map radial) := by
                simp only [Category.assoc]
          _ = P'.singularHomologyδ R 2 1 ≫
                (((AlgebraicTopology.singularHomologyFunctor _ 1).obj R).map radial) := by
                rw [hδι]; rfl
      have hbridge_FR :
          P'.reducedSingularHomologyδ (F.obj R) 1 ≫
              (TauCeti.reducedSingularHomologyFunctor (F.obj R) 1).map radial =
            (P'.singularHomologyδ (F.obj R) 2 1 ≫
              (((AlgebraicTopology.singularHomologyFunctor _ 1).obj (F.obj R)).map radial)) ≫
                ((TauCeti.reducedSingularHomologySuccIso (F.obj R) 0).app Sphere).inv := by
        refine (Iso.eq_comp_inv
          ((TauCeti.reducedSingularHomologySuccIso (F.obj R) 0).app Sphere)).mpr ?_
        have hιnat :
            (TauCeti.reducedSingularHomologyFunctor (F.obj R) 1).map radial ≫
                ((TauCeti.reducedSingularHomologySuccIso (F.obj R) 0).app Sphere).hom =
              ((TauCeti.reducedSingularHomologySuccIso (F.obj R) 0).app Snd).hom ≫
                (((AlgebraicTopology.singularHomologyFunctor _ 1).obj (F.obj R)).map radial) :=
          ((TauCeti.reducedSingularHomologySuccIso (F.obj R) 0).hom.naturality radial)
        have hδι : P'.reducedSingularHomologyδ (F.obj R) 1 ≫
            ((TauCeti.reducedSingularHomologySuccIso (F.obj R) 0).app Snd).hom =
            P'.singularHomologyδ (F.obj R) 2 1 := by
          simpa [← TauCeti.reducedSingularHomologySuccIso_hom, Iso.app_hom] using
            P'.reducedSingularHomologyδ_comp_ι (F.obj R) 1
        calc
          (P'.reducedSingularHomologyδ (F.obj R) 1 ≫
                (TauCeti.reducedSingularHomologyFunctor (F.obj R) 1).map radial) ≫
                ((TauCeti.reducedSingularHomologySuccIso (F.obj R) 0).app Sphere).hom =
              P'.reducedSingularHomologyδ (F.obj R) 1 ≫
                ((TauCeti.reducedSingularHomologyFunctor (F.obj R) 1).map radial ≫
                  ((TauCeti.reducedSingularHomologySuccIso (F.obj R) 0).app Sphere).hom) := by
                simp only [Category.assoc]
          _ = P'.reducedSingularHomologyδ (F.obj R) 1 ≫
                (((TauCeti.reducedSingularHomologySuccIso (F.obj R) 0).app Snd).hom ≫
                  (((AlgebraicTopology.singularHomologyFunctor _ 1).obj (F.obj R)).map
                    radial)) := by
                rw [hιnat]
          _ = (P'.reducedSingularHomologyδ (F.obj R) 1 ≫
                ((TauCeti.reducedSingularHomologySuccIso (F.obj R) 0).app Snd).hom) ≫
                (((AlgebraicTopology.singularHomologyFunctor _ 1).obj (F.obj R)).map
                  radial) := by
                simp only [Category.assoc]
          _ = P'.singularHomologyδ (F.obj R) 2 1 ≫
                (((AlgebraicTopology.singularHomologyFunctor _ 1).obj (F.obj R)).map
                  radial) := by
                rw [hδι]; rfl
      have hord_R :
          (TauCeti.singularHomologyComplSingletonIsoOfOrientation R
              (OpenPartialHomeomorph.refl _) (OpenPartialHomeomorph.mem_refl_source 0) oL hE).hom =
            ((P'.singularHomologyδ R 2 1 ≫
                (((AlgebraicTopology.singularHomologyFunctor _ 1).obj R).map radial)) ≫
              ((TauCeti.reducedSingularHomologySuccIso R 0).app Sphere).inv) ≫
                (TauCeti.reducedSingularHomologySphereIsoOfOrientation R oL hE).hom := by
        calc
          _ = P'.reducedSingularHomologyδ R 1 ≫
                (TauCeti.reducedSingularHomologyFunctor R 1).map radial ≫
                  (TauCeti.reducedSingularHomologySphereIsoOfOrientation R oL hE).hom := hrefl_R
          _ = (P'.reducedSingularHomologyδ R 1 ≫
                (TauCeti.reducedSingularHomologyFunctor R 1).map radial) ≫
                  (TauCeti.reducedSingularHomologySphereIsoOfOrientation R oL hE).hom := by
                simp only [Category.assoc]
          _ = _ := by rw [hbridge_R]
      have hord_FR :
          (TauCeti.singularHomologyComplSingletonIsoOfOrientation (F.obj R)
              (OpenPartialHomeomorph.refl _) (OpenPartialHomeomorph.mem_refl_source 0) oL hE).hom =
            ((P'.singularHomologyδ (F.obj R) 2 1 ≫
                (((AlgebraicTopology.singularHomologyFunctor _ 1).obj (F.obj R)).map radial)) ≫
              ((TauCeti.reducedSingularHomologySuccIso (F.obj R) 0).app Sphere).inv) ≫
                (TauCeti.reducedSingularHomologySphereIsoOfOrientation (F.obj R) oL hE).hom := by
        calc
          _ = P'.reducedSingularHomologyδ (F.obj R) 1 ≫
                (TauCeti.reducedSingularHomologyFunctor (F.obj R) 1).map radial ≫
                  (TauCeti.reducedSingularHomologySphereIsoOfOrientation (F.obj R) oL hE).hom :=
            hrefl_FR
          _ = (P'.reducedSingularHomologyδ (F.obj R) 1 ≫
                (TauCeti.reducedSingularHomologyFunctor (F.obj R) 1).map radial) ≫
                  (TauCeti.reducedSingularHomologySphereIsoOfOrientation (F.obj R) oL hE).hom := by
                simp only [Category.assoc]
          _ = _ := by rw [hbridge_FR]
      have hradial :
          (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 1).inv.app TopPair.snd ≫
              F.map (((AlgebraicTopology.singularHomologyFunctor _ 1).obj R).map radial) =
            ((AlgebraicTopology.singularHomologyFunctor _ 1).obj (F.obj R)).map radial ≫
              (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 1).inv.app Sphere :=
        ((CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 1).inv.naturality radial).symm
      have hsphere' :
          (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 1).inv.app Sphere ≫
              F.map (((TauCeti.reducedSingularHomologySuccIso R 0).app Sphere).inv ≫
                (TauCeti.reducedSingularHomologySphereIsoOfOrientation R oL hE).hom) =
            ((TauCeti.reducedSingularHomologySuccIso (F.obj R) 0).app Sphere).inv ≫
              (TauCeti.reducedSingularHomologySphereIsoOfOrientation (F.obj R) oL hE).hom := by
        have hsphereApp :
            (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 1).hom.app Sphere ≫
                (((TauCeti.reducedSingularHomologySuccIso (F.obj R) 0).app Sphere).inv ≫
                  (TauCeti.reducedSingularHomologySphereIsoOfOrientation (F.obj R) oL hE).hom) =
              F.map (((TauCeti.reducedSingularHomologySuccIso R 0).app Sphere).inv ≫
                (TauCeti.reducedSingularHomologySphereIsoOfOrientation R oL hE).hom) := by
          simpa [Iso.app_inv] using hsphere
        have h' := congrArg
          (fun t =>
            (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 1).inv.app Sphere ≫ t)
          hsphereApp
        simpa [Category.assoc, Iso.inv_hom_id_assoc] using h'.symm
      -- Assemble via the ordinary reading; expected types from LHS bridge radial.
      rw [hord_R, hord_FR]
      -- Expand F.map (((δ ≫ map) ≫ Succ.inv) ≫ sphere) one layer at a time
      -- so each step keeps an expected type for `radial`.
      have hexpand1 :
          F.map (((P'.singularHomologyδ R 2 1 ≫
              (((AlgebraicTopology.singularHomologyFunctor _ 1).obj R).map radial)) ≫
            ((TauCeti.reducedSingularHomologySuccIso R 0).app Sphere).inv) ≫
              (TauCeti.reducedSingularHomologySphereIsoOfOrientation R oL hE).hom) =
            F.map ((P'.singularHomologyδ R 2 1 ≫
                (((AlgebraicTopology.singularHomologyFunctor _ 1).obj R).map radial)) ≫
              ((TauCeti.reducedSingularHomologySuccIso R 0).app Sphere).inv) ≫
              F.map (TauCeti.reducedSingularHomologySphereIsoOfOrientation R oL hE).hom :=
        CategoryTheory.Functor.map_comp _ _ _
      have hexpand2 :
          F.map ((P'.singularHomologyδ R 2 1 ≫
              (((AlgebraicTopology.singularHomologyFunctor _ 1).obj R).map radial)) ≫
            ((TauCeti.reducedSingularHomologySuccIso R 0).app Sphere).inv) =
            F.map (P'.singularHomologyδ R 2 1 ≫
                (((AlgebraicTopology.singularHomologyFunctor _ 1).obj R).map radial)) ≫
              F.map ((TauCeti.reducedSingularHomologySuccIso R 0).app Sphere).inv :=
        CategoryTheory.Functor.map_comp _ _ _
      have hexpand3 :
          F.map (P'.singularHomologyδ R 2 1 ≫
              (((AlgebraicTopology.singularHomologyFunctor _ 1).obj R).map radial)) =
            F.map (P'.singularHomologyδ R 2 1) ≫
              F.map (((AlgebraicTopology.singularHomologyFunctor _ 1).obj R).map radial) :=
        CategoryTheory.Functor.map_comp _ _ _
      rw [hexpand1, hexpand2, hexpand3]
      -- Flatten to J' ≫ F.map δ ≫ F.map map ≫ F.map Succ.inv ≫ F.map sphere.
      simp only [Category.assoc]
      erw [← Category.assoc, hdelta]
      -- Reassoc form of hradial so it matches under right-associated ≫.
      have hradial' :
          (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 1).inv.app TopPair.snd ≫
              F.map (((AlgebraicTopology.singularHomologyFunctor _ 1).obj R).map radial) ≫
                F.map ((TauCeti.reducedSingularHomologySuccIso R 0).app Sphere).inv ≫
                  F.map (TauCeti.reducedSingularHomologySphereIsoOfOrientation R oL hE).hom =
            ((AlgebraicTopology.singularHomologyFunctor _ 1).obj (F.obj R)).map radial ≫
              (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 1).inv.app Sphere ≫
                F.map ((TauCeti.reducedSingularHomologySuccIso R 0).app Sphere).inv ≫
                  F.map (TauCeti.reducedSingularHomologySphereIsoOfOrientation R oL hE).hom := by
        rw [← Category.assoc, ← Category.assoc, hradial]
        exact Category.assoc _ _ _
      -- Flatten (δ ≫ ObjComp) ≫ rest without simp (avoids left.homology transparency).
      erw [Category.assoc, hradial']
      have hsphereF :
          F.map ((TauCeti.reducedSingularHomologySuccIso R 0).app Sphere).inv ≫
              F.map (TauCeti.reducedSingularHomologySphereIsoOfOrientation R oL hE).hom =
            F.map (((TauCeti.reducedSingularHomologySuccIso R 0).app Sphere).inv ≫
              (TauCeti.reducedSingularHomologySphereIsoOfOrientation R oL hE).hom) :=
        (CategoryTheory.Functor.map_comp F _ _).symm
      erw [hsphereF, hsphere']
      -- Parenthesize to match hord_FR.
      change _ = ((P'.singularHomologyδ (F.obj R) 2 1 ≫
          (((AlgebraicTopology.singularHomologyFunctor _ 1).obj (F.obj R)).map radial)) ≫
        ((TauCeti.reducedSingularHomologySuccIso (F.obj R) 0).app Sphere).inv) ≫
          (TauCeti.reducedSingularHomologySphereIsoOfOrientation (F.obj R) oL hE).hom
      simp only [Category.assoc]
      rfl
    -- Assemble: J ≫ F.map (mapIso_R.hom ≫ chart_R.hom) = mapIso_FR.hom ≫ chart_FR.hom.
    rw [hLI_R, hLI_FR]
    simp only [Iso.trans_hom, TopPair.singularHomologyMapIso_hom, Functor.map_comp]
    -- Convert hpair to the unfolded singularHomologyMap form.
    have hpair' :
        J ≫ F.map (TopPair.singularHomologyMap e.hom R (1 + 1)) =
          TopPair.singularHomologyMap e.hom (F.obj R) (1 + 1) ≫ J' := by
      simpa [TopPair.singularHomologyMapIso_hom] using hpair
    calc
      J ≫ F.map (TopPair.singularHomologyMap e.hom R (1 + 1)) ≫
            F.map (TauCeti.singularHomologyComplSingletonIsoOfOrientation R
              (OpenPartialHomeomorph.refl _) (OpenPartialHomeomorph.mem_refl_source 0) oL hE).hom =
          (TopPair.singularHomologyMap e.hom (F.obj R) (1 + 1) ≫ J') ≫
            F.map (TauCeti.singularHomologyComplSingletonIsoOfOrientation R
              (OpenPartialHomeomorph.refl _) (OpenPartialHomeomorph.mem_refl_source 0) oL hE).hom := by
            rw [← Category.assoc, hpair']
      _ = TopPair.singularHomologyMap e.hom (F.obj R) (1 + 1) ≫
            (J' ≫ F.map (TauCeti.singularHomologyComplSingletonIsoOfOrientation R
              (OpenPartialHomeomorph.refl _) (OpenPartialHomeomorph.mem_refl_source 0) oL hE).hom) := by
            rw [Category.assoc]
      _ = TopPair.singularHomologyMap e.hom (F.obj R) (1 + 1) ≫
            (TauCeti.singularHomologyComplSingletonIsoOfOrientation (F.obj R)
              (OpenPartialHomeomorph.refl _) (OpenPartialHomeomorph.mem_refl_source 0) oL hE).hom := by
            rw [hchart]
  have hintertwine :
      (Orientation.localHomologyIso (F.obj R) ω hω).inv ≫ J =
        F.map (Orientation.localHomologyIso R ω hω).inv := by
    -- Rearrange hintertwine_hom: J ≫ F.map hom_R = hom_FR.
    have hJ :
        J = (Orientation.localHomologyIso (F.obj R) ω hω).hom ≫
          F.map (Orientation.localHomologyIso R ω hω).inv := by
      calc
        J = J ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = J ≫ F.map (𝟙 _) := by rw [← CategoryTheory.Functor.map_id]
        _ = J ≫ F.map ((Orientation.localHomologyIso R ω hω).hom ≫
              (Orientation.localHomologyIso R ω hω).inv) := by
            rw [Iso.hom_inv_id]
        _ = J ≫ F.map (Orientation.localHomologyIso R ω hω).hom ≫
              F.map (Orientation.localHomologyIso R ω hω).inv := by
            rw [CategoryTheory.Functor.map_comp]
        _ = (Orientation.localHomologyIso (F.obj R) ω hω).hom ≫
              F.map (Orientation.localHomologyIso R ω hω).inv := by
            rw [← Category.assoc, hintertwine_hom]
    exact (Iso.inv_comp_eq _).mpr hJ
  have hcomp :
      (Orientation.localHomologyIso (ModuleCat.of ℤ (ULift ℤ)) ω hω).inv ≫ transport =
        g ≫ F.map (Orientation.localHomologyIso R ω hω).inv := by
    rw [hfactor, ← Category.assoc, hnat, Category.assoc, hintertwine]
  -- Goal is an application of `transport`; match the let-bound name.
  change transport.hom (Orientation.localOrientation ω hω).val =
      (Orientation.localHomologyIso R ω hω).inv.hom 1
  -- Replace the raw generator by inv_Z.hom 1.
  rw [← Orientation.localHomologyIso_inv_one ω hω]
  -- Apply the morphism equality on the unit.
  have happly :=
    congrArg (fun φ : ModuleCat.of ℤ (ULift ℤ) ⟶ F.obj (P.singularHomology R (1 + 1)) =>
      φ.hom (1 : ULift ℤ)) hcomp
  simp only [ConcreteCategory.comp_apply] at happly
  -- happly: transport.hom (inv_Z.hom 1) = (F.map inv_R).hom (g.hom 1)
  rw [happly]
  -- g sends 1 to 1 in ℂ, and F.map is the identity on underlying maps.
  have hg1 : g.hom (1 : ULift ℤ) = (1 : ℂ) := by
    change ModuleCat.uliftUnitToRestrictScalars f (1 : ULift ℤ) = (1 : ℂ)
    rw [ModuleCat.uliftUnitToRestrictScalars_apply, ULift.one_down, map_one]
  rw [hg1]
  rfl

end HodgeAtoms
