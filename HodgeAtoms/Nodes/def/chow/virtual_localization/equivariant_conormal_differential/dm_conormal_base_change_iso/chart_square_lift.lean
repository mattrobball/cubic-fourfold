module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.inverse_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.inverse_image_section_locally_pulled_back
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.dmConormalBaseChangeRingMap.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.module_pullback_square_mate
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.base_ring_map_pulled_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api

public section

open CategoryTheory CategoryTheory.Sheaf Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- Over a 2-commutative square of Deligne–Mumford stacks, a chart function pulled back along a
point of a chart of `X` is, locally, a chart function of `X'` on a chart lying over that chart. -/
theorem exists_dmChart_square_lift {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : @CategoryTheory.Iso (F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g.vcomp i) (i'.vcomp f))
    (Z : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    {W : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor}
    (p : ((inducedEtaleRingedToposMorphism g hF hF').geometric.L.obj ((presheafToSheaf
      (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op W))
    (q : ((inducedEtaleGeometricMorphism i hX hF).L.obj ((presheafToSheaf
      (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj Z.object))).obj.obj
        (op V)) :
    ∃ R ∈ etaleTopology F'.toSchPseudofunctor W, ∀ ⦃W' : AlgebraicSpaceEtaleObject
        F'.toSchPseudofunctor⦄ (w : W' ⟶ W), R w →
      ∃ (Z' : SchemeChartEtaleObjectData X'.toSchPseudofunctor)
        (τ : ((inducedEtaleGeometricMorphism i' hX' hF').L.obj ((presheafToSheaf
          (etaleTopology X'.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj Z'.object))).obj.obj (op W'))
        (m : ((sectionPairFunctor f hX hX').obj Z.object).obj.obj (op Z'.object)),
        ∀ h : Γ(Z.U, ⊤),
          (dmConormalAmbientRing i' hX' hF').obj.map w.op
              (cotangentPulledBackRingSections
                (inducedEtaleRingedToposMorphism g hF hF').geometric
                (dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c) p
                (cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i hX hF)
                  (𝟙 (dmConormalAmbientRing i hX hF)) q (dmChartFunction Z h))) =
            cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i' hX' hF')
              (𝟙 (dmConormalAmbientRing i' hX' hF')) τ
              (dmChartFunction Z' ((relativeChartMap f hX' hX Z' Z m).appTop h)) := by
  let ri := inducedEtaleRingedToposMorphism i hX hF
  let rg := inducedEtaleRingedToposMorphism g hF hF'
  let rf := inducedEtaleRingedToposMorphism f hX hX'
  let ri' := inducedEtaleRingedToposMorphism i' hX' hF'
  let e := etaleRingedToposSquareIso hF hX hF' hX' i f g i' c
  let aZ := (presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
    (yoneda.obj Z.object)
  let G := rf.geometric.L.obj aZ
  -- the composite of the two points, moved across the square
  let s1 := ((sheafificationAdjunction (etaleTopology F'.toSchPseudofunctor)
    (Type (u + 1))).homEquiv (yoneda.obj W) (rg.geometric.L.obj ((presheafToSheaf
      (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj V)))).symm
        (yonedaEquiv.symm p)
  let s2 := ((sheafificationAdjunction (etaleTopology F.toSchPseudofunctor)
    (Type (u + 1))).homEquiv (yoneda.obj V) (ri.geometric.L.obj aZ)).symm (yonedaEquiv.symm q)
  let Φ := s1 ≫ rg.geometric.L.map s2 ≫ e.toGeometricIso.alpha.hom.app aZ
  let y : (ri'.geometric.L.obj G).obj.obj (op W) :=
    yonedaEquiv ((sheafificationAdjunction (etaleTopology F'.toSchPseudofunctor)
      (Type (u + 1))).homEquiv (yoneda.obj W) (ri'.geometric.L.obj G) Φ)
  refine exists_covering_of_covering _
    (inverseImage_section_locally_pulledBack ri'.geometric G W y) _ fun W₁ w₁ hw₁ => ?_
  obtain ⟨Z₀, a, s, hs⟩ := hw₁
  obtain ⟨R, hR, h⟩ := dmPoint_lift_chart i' hX' hF' Z₀ a
  refine ⟨R, hR, fun W' w hw => ?_⟩
  obtain ⟨Z', π, τ, hτ⟩ := h w hw
  let s' : G.obj.obj (op Z'.object) := G.obj.map π.op s
  obtain ⟨m, hm⟩ := dmSectionPairPoint_surjective f hX hX' Z.object Z'.object s'
  refine ⟨Z', τ, m, fun z => ?_⟩
  let sec := fun (Y : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (t : G.obj.obj (op Y)) =>
    ((sheafificationAdjunction (etaleTopology X'.toSchPseudofunctor)
      (Type (u + 1))).homEquiv (yoneda.obj Y) G).symm (yonedaEquiv.symm t)
  -- the point of the square obtained is the pulled back section at `τ`
  have hy : (ri'.geometric.L.obj G).obj.map (w ≫ w₁).op y =
      (ri'.geometric.L.map (sec Z'.object s')).hom.app (op W') τ := by
    have e1 : (ri'.geometric.L.obj G).obj.map w₁.op y =
        (ri'.geometric.L.map (sec Z₀ s)).hom.app (op W₁) a := by
      refine hs.trans ?_
      have e2 : (ri'.geometric.adj.unit.app G).hom.app (op Z₀) s =
          ((ri'.geometric.adj.homEquiv G (ri'.geometric.L.obj G)) (𝟙 _)).hom.app (op Z₀) s := by
        rw [Adjunction.homEquiv_id]
      rw [e2, evaluateDirectImageSection_transpose, Category.comp_id]
    have e3 : (ri'.geometric.L.obj G).obj.map (w ≫ w₁).op y =
        (ri'.geometric.L.obj G).obj.map w.op ((ri'.geometric.L.obj G).obj.map w₁.op y) := by
      rw [op_comp, Functor.map_comp]
      rfl
    rw [e3, e1]
    refine (NatTrans.naturality_apply (ri'.geometric.L.map (sec Z₀ s)).hom w.op a).symm.trans ?_
    have e4 : sec Z'.object s' =
        (presheafToSheaf (etaleTopology X'.toSchPseudofunctor) (Type (u + 1))).map
          (yoneda.map π) ≫ sec Z₀ s := (sheafifiedSection_map π G s).symm
    rw [e4, Functor.map_comp]
    exact (congrArg ((ri'.geometric.L.map (sec Z₀ s)).hom.app (op W')) hτ.symm).trans rfl
  let pW : (rg.geometric.L.obj ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
      (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op W') :=
    (rg.geometric.L.obj ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
      (Type (u + 1))).obj (yoneda.obj V))).obj.map (w ≫ w₁).op p
  have H : ((sheafificationAdjunction (etaleTopology F'.toSchPseudofunctor)
        (Type (u + 1))).homEquiv (yoneda.obj W') (rg.geometric.L.obj ((presheafToSheaf
          (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj V)))).symm
            (yonedaEquiv.symm pW) ≫ rg.geometric.L.map s2 ≫
          e.toGeometricIso.alpha.hom.app aZ =
      ((sheafificationAdjunction (etaleTopology F'.toSchPseudofunctor)
        (Type (u + 1))).homEquiv (yoneda.obj W') (ri'.geometric.L.obj ((presheafToSheaf
          (etaleTopology X'.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj Z'.object)))).symm (yonedaEquiv.symm τ) ≫
        ri'.geometric.L.map (sec Z'.object s') := by
    have h1 := sheafifiedSection_map (J := etaleTopology F'.toSchPseudofunctor) (w ≫ w₁)
      (rg.geometric.L.obj ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
        (Type (u + 1))).obj (yoneda.obj V))) p
    have h2 : ((sheafificationAdjunction (etaleTopology F'.toSchPseudofunctor)
        (Type (u + 1))).homEquiv (yoneda.obj W) (ri'.geometric.L.obj G)).symm
          (yonedaEquiv.symm y) = Φ := by
      exact (congrArg _ (Equiv.symm_apply_apply yonedaEquiv _)).trans
        (Equiv.symm_apply_apply _ Φ)
    have h3 := sheafifiedSection_map (J := etaleTopology F'.toSchPseudofunctor) (w ≫ w₁)
      (ri'.geometric.L.obj G) y
    rw [h2, hy] at h3
    refine (congrArg (· ≫ rg.geometric.L.map s2 ≫ e.toGeometricIso.alpha.hom.app aZ)
      h1.symm).trans ((Category.assoc _ _ _).trans (h3.trans ?_))
    refine Eq.trans ?_ ((sheafificationAdjunction (etaleTopology F'.toSchPseudofunctor)
      (Type (u + 1))).homEquiv_naturality_right_symm (yonedaEquiv.symm τ)
        (ri'.geometric.L.map (sec Z'.object s')))
    refine congrArg _ ?_
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have key := squareBaseRingMap_pulledBackRingSections ri ri' rf rg e q pW s' τ H
    (dmChartFunction Z z)
  have hb : dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c =
      (RingedToposMorphism.squareBaseRingMap ri ri' rf rg e).1 :=
    dmConormalBaseChangeRingMap_eq_squareBaseRingMap hF hX hF' hX' i f g i' c
  have hs' : cotangentPulledBackRingSections rf.geometric rf.structureMap s'
      (dmChartFunction Z z) =
        dmChartFunction Z' ((relativeChartMap f hX' hX Z' Z m).appTop z) := by
    rw [← hm]
    refine ((ringedInverseImage_sections_locally_pulledBack rf.geometric
      (structureSheafCommRing X.toSchPseudofunctor)).2 rf.structureMap _ _).trans ?_
    exact dmStructureMap_chartFunction f hX hX' Z' Z m z
  -- restriction of the pulled back function is pulling back along the restricted point
  have hres : (dmConormalAmbientRing i' hX' hF').obj.map (w ≫ w₁).op
        (cotangentPulledBackRingSections rg.geometric
          (dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c) p
          (cotangentPulledBackRingSections ri.geometric (𝟙 _) q (dmChartFunction Z z))) =
      cotangentPulledBackRingSections rg.geometric
          (dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c) pW
          (cotangentPulledBackRingSections ri.geometric (𝟙 _) q (dmChartFunction Z z)) := by
    let x := cotangentPulledBackRingSections ri.geometric (𝟙 _) q (dmChartFunction Z z)
    have hp : (rg.geometric.L.obj ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
          (Type (u + 1))).obj (yoneda.obj V))).obj.map (w ≫ w₁).op p =
        (rg.geometric.L.map ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
          (Type (u + 1))).map (yoneda.map (𝟙 V)))).hom.app (op W') pW := by
      simp only [CategoryTheory.Functor.map_id]
      rfl
    have h1 := pulledBackRingSections_restrict rg.geometric (dmConormalAmbientRing i hX hF)
      (𝟙 V) (w ≫ w₁) p pW hp x
    have h2 : (dmConormalAmbientRing i hX hF).obj.map (𝟙 V).op x = x := by
      change (dmConormalAmbientRing i hX hF).obj.map (𝟙 (op V)) x = x
      rw [CategoryTheory.Functor.map_id]
      rfl
    rw [h2] at h1
    let b := dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c
    have hb1 := (ringedInverseImage_sections_locally_pulledBack rg.geometric
      (dmConormalAmbientRing i hX hF)).2 b p x
    have hb2 := (ringedInverseImage_sections_locally_pulledBack rg.geometric
      (dmConormalAmbientRing i hX hF)).2 b pW x
    refine (congrArg ((dmConormalAmbientRing i' hX' hF').obj.map (w ≫ w₁).op) hb1).trans ?_
    refine (NatTrans.naturality_apply b.hom (w ≫ w₁).op _).symm.trans ?_
    exact (congrArg (b.hom.app (op W')) h1).trans hb2.symm
  rw [← hb, hs'] at key
  exact hres.trans key

end HodgeAtoms
