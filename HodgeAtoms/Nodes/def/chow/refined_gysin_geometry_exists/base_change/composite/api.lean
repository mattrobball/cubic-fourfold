module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
import all HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_lift_pullback_comp
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_induced_etale_comp_iso
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_induced_etale_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_etale_square_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_ringed_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso_eq_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism

public section

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

private theorem mpTwoIso_trans' {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    {f g h : Sheaf.RingedToposMorphism R S}
    (a : Sheaf.RingedToposMorphism.Iso f g) (b : Sheaf.RingedToposMorphism.Iso g h) :
    Sheaf.modulePullbackTwoIso.{u + 1} (a.trans b) =
      Sheaf.modulePullbackTwoIso.{u + 1} a ≪≫ Sheaf.modulePullbackTwoIso.{u + 1} b :=
  Sheaf.modulePullback_coherence.2.1 a b

private theorem coherence_chain {C : Type*} [Category C]
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C} {a : x₀ ⟶ x₁} {b : x₁ ⟶ x₂} {c : x₂ ⟶ x₃} {d : x₃ ⟶ x₄}
    {e : x₀ ⟶ x₅} {f : x₅ ⟶ x₄} {g : x₄ ⟶ x₆} {h : x₆ ⟶ x₇} {i : x₃ ⟶ x₈} {j : x₈ ⟶ x₇}
    {y₁ y₂ : C} {k : x₂ ⟶ y₁} {l : y₁ ⟶ x₈} {m : x₅ ⟶ y₂} {n : y₂ ⟶ x₆}
    (hP : a ≫ b ≫ c ≫ d = e ≫ f) (hA : d ≫ g ≫ h = i ≫ j)
    (hS1 : c ≫ i = k ≫ l) (hS2 : f ≫ g = m ≫ n) :
    (e ≫ m) ≫ n ≫ h = a ≫ (b ≫ k) ≫ l ≫ j := by
  simp only [Category.assoc]
  rw [← reassoc_of% hS2, ← reassoc_of% hP, hA, reassoc_of% hS1]

/-- A pentagon of ringed-topos morphisms gives the pentagon of module pullbacks. -/
private theorem modulePullbackCompIso_pentagon
    {C₁ C₂ C₃ C₄ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
    [Category.{u + 1} C₃] [Category.{u + 1} C₄]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {J₃ : GrothendieckTopology C₃} {J₄ : GrothendieckTopology C₄}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₄.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J₂ AddCommGrpCat.{u + 1}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₃ AddCommGrpCat.{u + 1}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₄ AddCommGrpCat.{u + 1}] [J₄.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    {R₃ : Sheaf J₃ CommRingCat.{u + 1}} {R₄ : Sheaf J₄ CommRingCat.{u + 1}}
    {T : Sheaf.RingedToposMorphism R₁ R₂} {R : Sheaf.RingedToposMorphism R₂ R₃}
    {Q : Sheaf.RingedToposMorphism R₃ R₄} {Trt : Sheaf.RingedToposMorphism R₁ R₃}
    {Rqr : Sheaf.RingedToposMorphism R₂ R₄} {H H' : Sheaf.RingedToposMorphism R₁ R₄}
    (θ : Sheaf.RingedToposMorphism.Iso H H')
    (a : Sheaf.RingedToposMorphism.Iso H' (Trt.comp Q))
    (b : Sheaf.RingedToposMorphism.Iso H (T.comp Rqr))
    (c : Sheaf.RingedToposMorphism.Iso Trt (T.comp R))
    (d : Sheaf.RingedToposMorphism.Iso Rqr (R.comp Q))
    (e₁ : Sheaf.RingedToposMorphism.Iso (Trt.comp Q) ((T.comp R).comp Q))
    (e₂ : Sheaf.RingedToposMorphism.Iso (T.comp Rqr) (T.comp (R.comp Q)))
    (he₁ : e₁.toGeometricIso.alpha =
      Functor.isoWhiskerRight c.toGeometricIso.alpha Q.geometric.L)
    (he₂ : e₂.toGeometricIso.alpha =
      Functor.isoWhiskerLeft T.geometric.L d.toGeometricIso.alpha)
    (hpent : θ.trans (a.trans (e₁.trans (Sheaf.RingedToposMorphism.associator T R Q))) =
      b.trans e₂)
    (M : SheafOfModules.{u + 1} (ringCatSheaf R₁)) :
    ((Sheaf.modulePullbackTwoIso.{u + 1} b).hom.app M ≫
        (Sheaf.modulePullbackCompIso.{u + 1} T Rqr).hom.app M) ≫
      (Sheaf.modulePullbackTwoIso.{u + 1} d).hom.app ((Sheaf.modulePullback.{u + 1} _ _ T).obj M) ≫
        (Sheaf.modulePullbackCompIso.{u + 1} R Q).hom.app
          ((Sheaf.modulePullback.{u + 1} _ _ T).obj M) =
      (Sheaf.modulePullbackTwoIso.{u + 1} θ).hom.app M ≫
        ((Sheaf.modulePullbackTwoIso.{u + 1} a).hom.app M ≫
          (Sheaf.modulePullbackCompIso.{u + 1} Trt Q).hom.app M) ≫
        (Sheaf.modulePullback.{u + 1} _ _ Q).map
          ((Sheaf.modulePullbackTwoIso.{u + 1} c).hom.app M ≫
            (Sheaf.modulePullbackCompIso.{u + 1} T R).hom.app M) := by
  obtain ⟨e₁', he₁', hsq₁⟩ := (Sheaf.modulePullback_coherence.2.2.2.2 Trt (T.comp R) Q Q).1 c
  obtain ⟨e₂', he₂', hsq₂⟩ := (Sheaf.modulePullback_coherence.2.2.2.2 T T Rqr (R.comp Q)).2 d
  have h1eq : e₁ = e₁' :=
    Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq e₁ e₁' (he₁.trans he₁'.symm)
  have h2eq : e₂ = e₂' :=
    Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq e₂ e₂' (he₂.trans he₂'.symm)
  subst h1eq; subst h2eq
  have hA := congrArg (fun i => i.hom.app M) (Sheaf.modulePullback_coherence.2.2.1 T R Q)
  have hP := congrArg (fun e => (Sheaf.modulePullbackTwoIso.{u + 1} e).hom.app M) hpent
  have hS1 := congrArg (fun i => i.hom.app M) hsq₁
  have hS2 := congrArg (fun i => i.hom.app M) hsq₂
  rw [mpTwoIso_trans', mpTwoIso_trans', mpTwoIso_trans', mpTwoIso_trans'] at hP
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.comp_id] at hA hP hS1 hS2
  rw [Functor.map_comp]
  exact coherence_chain hP hA hS1 hS2

open HodgeAtoms.SchemeEtaleZariski AlgebraicGeometry in
/-- The component form of the base-change comparison. -/
private theorem normalChartEtaleModulePullbackComparison_hom_app_rfl {T' T : Scheme.{u}}
    (g : T' ⟶ T) (M : T.Modules) :
    (normalChartEtaleModulePullbackComparison g).hom.app M =
      (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T')).map
          ((asIso (nativeZariskiLift_pullback g)).inv.app M) ≫
        (Sheaf.modulePullbackCompIso.{u + 1}
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
          (etaleZariskiRingedToposMorphism T')).inv.app
          ((nativeZariskiModuleLift T).obj M) ≫
        (Sheaf.modulePullbackTwoIso.{u + 1}
          ((schemeEtaleZariskiRingedSquare g).choose)).hom.app
          ((nativeZariskiModuleLift T).obj M) ≫
        (Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism T)
          (inducedEtaleRingedToposMorphism (schemeStackMap g)
            (schemeStack_isDeligneMumford T)
            (schemeStack_isDeligneMumford T'))).hom.app
          ((nativeZariskiModuleLift T).obj M) := by
  simp only [normalChartEtaleModulePullbackComparison, NatIso.ofComponents_hom_app]


open HodgeAtoms.SchemeEtaleZariski AlgebraicGeometry in
/-- The inverse native pullback comparison along a composite, decomposed:
the inverse of the composite comparison is the composite of the inverse
scheme pullback-composition isomorphism, the inverses of the factor
comparisons, and the inverse 2-cell and composition comparisons. -/
private theorem asIso_nativeZariskiLift_pullback_inv_app_comp {T₀ T₁ T₂ : Scheme.{u}}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (z : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)))
    (M : T₂.Modules) :
    (asIso (nativeZariskiLift_pullback (f ≫ g))).inv.app M =
      (nativeZariskiModuleLift T₀).map ((Scheme.Modules.pullbackComp f g).inv.app M) ≫
        (asIso (nativeZariskiLift_pullback f)).inv.app ((Scheme.Modules.pullback g).obj M) ≫
        (Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).map
          ((asIso (nativeZariskiLift_pullback g)).inv.app M) ≫
        (Sheaf.modulePullbackCompIso.{u + 1}
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).inv.app
          ((nativeZariskiModuleLift T₂).obj M) ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} z).inv.app
          ((nativeZariskiModuleLift T₂).obj M) := by
  have h := nativeZariskiLift_pullback_comp f g z M
  apply (cancel_epi ((nativeZariskiLift_pullback (f ≫ g)).app M)).mp
  simp [Category.assoc, h]

/-- The invertible 2-cell between two ringed-topos morphisms induced by an
equality of the morphisms. Reducible: it is only a name for the transport
along the equality. -/
@[reducible]
private noncomputable def ringedToposIsoOfEq
    {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    {f g : Sheaf.RingedToposMorphism R S} (h : f = g) :
    Sheaf.RingedToposMorphism.Iso f g :=
  h ▸ Sheaf.RingedToposMorphism.Iso.refl f

/-- The comparison composite attached to a square of ringed-topos morphisms:
the inverse composition comparison, the square's two-cell comparison, and the
composition comparison. -/
noncomputable def squareComparison
    {C₁ C₂ C₃ C₄ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
    [Category.{u + 1} C₃] [Category.{u + 1} C₄]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {J₃ : GrothendieckTopology C₃} {J₄ : GrothendieckTopology C₄}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₄.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J₂ AddCommGrpCat.{u + 1}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₃ AddCommGrpCat.{u + 1}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₄ AddCommGrpCat.{u + 1}] [J₄.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    {R₃ : Sheaf J₃ CommRingCat.{u + 1}} {R₄ : Sheaf J₄ CommRingCat.{u + 1}}
    {z : Sheaf.RingedToposMorphism R₁ R₂} {e' : Sheaf.RingedToposMorphism R₂ R₃}
    {e : Sheaf.RingedToposMorphism R₁ R₄} {i : Sheaf.RingedToposMorphism R₄ R₃}
    (s : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp z e')
      (Sheaf.RingedToposMorphism.comp e i))
    (M : SheafOfModules.{u + 1} (ringCatSheaf R₁)) :
    (Sheaf.modulePullback.{u + 1} _ _ e').obj ((Sheaf.modulePullback.{u + 1} _ _ z).obj M) ⟶
      (Sheaf.modulePullback.{u + 1} _ _ i).obj ((Sheaf.modulePullback.{u + 1} _ _ e).obj M) :=
  (Sheaf.modulePullbackCompIso.{u + 1} z e').inv.app M ≫
    (Sheaf.modulePullbackTwoIso.{u + 1} s).hom.app M ≫
    (Sheaf.modulePullbackCompIso.{u + 1} e i).hom.app M

/-- The two-cell comparison of a composite 2-cell with its symmetric cell is
the identity. -/
private theorem twoIso_hom_app_comp_symm
    {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    {f g : Sheaf.RingedToposMorphism R S} (a : Sheaf.RingedToposMorphism.Iso f g)
    (M : SheafOfModules.{u + 1} (ringCatSheaf R)) :
    (Sheaf.modulePullbackTwoIso.{u + 1} a).hom.app M ≫
      (Sheaf.modulePullbackTwoIso.{u + 1} (ringedToposIsoSymm a)).hom.app M = 𝟙 _ := by
  have hrefl : ∀ {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
      {J : GrothendieckTopology C} {K : GrothendieckTopology D}
      {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
      (ψ : Sheaf.RingedToposMorphism R S),
      (Sheaf.RingedToposMorphism.Iso.refl ψ).toGeometricIso.alpha =
        CategoryTheory.Iso.refl ψ.geometric.L := fun ψ => rfl
  have htrans : a.trans (ringedToposIsoSymm a) = Sheaf.RingedToposMorphism.Iso.refl f := by
    apply Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq
    simp only [Sheaf.RingedToposMorphism.Iso.trans_alpha, ringedToposIsoSymm_alpha, hrefl]
    ext X
    simp
  have h := congrArg (fun i => (Sheaf.modulePullbackTwoIso.{u + 1} i).hom.app M) htrans
  rw [mpTwoIso_trans'] at h
  have hrefl2 := Sheaf.modulePullback_coherence.1 f
  rw [hrefl2] at h
  simpa using h

/-- Naturality of the square comparison composite in the module. -/
theorem squareComparison_naturality
    {C₁ C₂ C₃ C₄ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
    [Category.{u + 1} C₃] [Category.{u + 1} C₄]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {J₃ : GrothendieckTopology C₃} {J₄ : GrothendieckTopology C₄}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₄.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J₂ AddCommGrpCat.{u + 1}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₃ AddCommGrpCat.{u + 1}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₄ AddCommGrpCat.{u + 1}] [J₄.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    {R₃ : Sheaf J₃ CommRingCat.{u + 1}} {R₄ : Sheaf J₄ CommRingCat.{u + 1}}
    {z : Sheaf.RingedToposMorphism R₁ R₂} {e' : Sheaf.RingedToposMorphism R₂ R₃}
    {e : Sheaf.RingedToposMorphism R₁ R₄} {i : Sheaf.RingedToposMorphism R₄ R₃}
    (s : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp z e')
      (Sheaf.RingedToposMorphism.comp e i))
    {M N : SheafOfModules.{u + 1} (ringCatSheaf R₁)} (φ : M ⟶ N) :
    (Sheaf.modulePullback.{u + 1} _ _ e').map ((Sheaf.modulePullback.{u + 1} _ _ z).map φ) ≫
        squareComparison s N =
      squareComparison s M ≫
        (Sheaf.modulePullback.{u + 1} _ _ i).map ((Sheaf.modulePullback.{u + 1} _ _ e).map φ) := by
  exact ((Sheaf.modulePullbackCompIso.{u + 1} z e').inv ≫
    (Sheaf.modulePullbackTwoIso.{u + 1} s).hom ≫
    (Sheaf.modulePullbackCompIso.{u + 1} e i).hom).naturality φ

/-- Pasting law for square comparisons of ringed-topos morphisms: composing
the square comparisons of two vertically composable squares is the square
comparison of the pasted square, transported along the composition
comparisons of the two outer morphisms. -/
private theorem squareComparison_paste
    {C₁ C₂ C₃ C₄ C₅ C₆ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
    [Category.{u + 1} C₃] [Category.{u + 1} C₄] [Category.{u + 1} C₅] [Category.{u + 1} C₆]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂} {J₃ : GrothendieckTopology C₃}
    {J₄ : GrothendieckTopology C₄} {J₅ : GrothendieckTopology C₅} {J₆ : GrothendieckTopology C₆}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₄.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₅.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₆.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J₂ AddCommGrpCat.{u + 1}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₃ AddCommGrpCat.{u + 1}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₄ AddCommGrpCat.{u + 1}] [J₄.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₅ AddCommGrpCat.{u + 1}] [J₅.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₆ AddCommGrpCat.{u + 1}] [J₆.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    {R₃ : Sheaf J₃ CommRingCat.{u + 1}} {R₄ : Sheaf J₄ CommRingCat.{u + 1}}
    {R₅ : Sheaf J₅ CommRingCat.{u + 1}} {R₆ : Sheaf J₆ CommRingCat.{u + 1}}
    {zg : Sheaf.RingedToposMorphism R₁ R₂} {zf : Sheaf.RingedToposMorphism R₂ R₃}
    {zgf : Sheaf.RingedToposMorphism R₁ R₃}
    {e₀ : Sheaf.RingedToposMorphism R₃ R₄} {e₁ : Sheaf.RingedToposMorphism R₂ R₅}
    {e₂ : Sheaf.RingedToposMorphism R₁ R₆}
    {ig : Sheaf.RingedToposMorphism R₆ R₅} {if' : Sheaf.RingedToposMorphism R₅ R₄}
    {igf : Sheaf.RingedToposMorphism R₆ R₄}
    {sg : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp zg e₁)
      (Sheaf.RingedToposMorphism.comp e₂ ig)}
    {sf : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp zf e₀)
      (Sheaf.RingedToposMorphism.comp e₁ if')}
    {sgf : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp zgf e₀)
      (Sheaf.RingedToposMorphism.comp e₂ igf)}
    {cz : Sheaf.RingedToposMorphism.Iso zgf (Sheaf.RingedToposMorphism.comp zg zf)}
    {ci : Sheaf.RingedToposMorphism.Iso igf (Sheaf.RingedToposMorphism.comp ig if')}
    (hs : sgf.trans (ringedToposCompWhiskerSecondIso e₂ ci) =
      (ringedToposCompWhiskerFirstIso cz e₀).trans
        ((Sheaf.RingedToposMorphism.associator zg zf e₀).trans
          ((ringedToposCompWhiskerSecondIso zg sf).trans
            ((ringedToposIsoSymm (Sheaf.RingedToposMorphism.associator zg e₁ if')).trans
              ((ringedToposCompWhiskerFirstIso sg if').trans
                (Sheaf.RingedToposMorphism.associator e₂ ig if'))))))
    (M : SheafOfModules.{u + 1} (ringCatSheaf R₁)) :
    squareComparison sgf M ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} ci).hom.app
          ((Sheaf.modulePullback.{u + 1} _ _ e₂).obj M) ≫
        (Sheaf.modulePullbackCompIso.{u + 1} ig if').hom.app
          ((Sheaf.modulePullback.{u + 1} _ _ e₂).obj M) =
      (Sheaf.modulePullback.{u + 1} _ _ e₀).map
          ((Sheaf.modulePullbackTwoIso.{u + 1} cz).hom.app M ≫
            (Sheaf.modulePullbackCompIso.{u + 1} zg zf).hom.app M) ≫
        squareComparison sf ((Sheaf.modulePullback.{u + 1} _ _ zg).obj M) ≫
        (Sheaf.modulePullback.{u + 1} _ _ if').map (squareComparison sg M) := by
  obtain ⟨c₁, hc₁α, hc₁⟩ := (Sheaf.modulePullback_coherence.2.2.2.2 zgf
    (Sheaf.RingedToposMorphism.comp zg zf) e₀ e₀).1 cz
  obtain ⟨c₂, hc₂α, hc₂⟩ := (Sheaf.modulePullback_coherence.2.2.2.2 zg zg
    (Sheaf.RingedToposMorphism.comp zf e₀) (Sheaf.RingedToposMorphism.comp e₁ if')).2 sf
  obtain ⟨c₃, hc₃α, hc₃⟩ := (Sheaf.modulePullback_coherence.2.2.2.2
    (Sheaf.RingedToposMorphism.comp zg e₁) (Sheaf.RingedToposMorphism.comp e₂ ig) if' if').1 sg
  obtain ⟨c₄, hc₄α, hc₄⟩ := (Sheaf.modulePullback_coherence.2.2.2.2 e₂ e₂ igf
    (Sheaf.RingedToposMorphism.comp ig if')).2 ci
  have h₁eq : c₁ = ringedToposCompWhiskerFirstIso cz e₀ :=
    Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq _ _
      (hc₁α.trans (ringedToposCompWhiskerFirstIso_alpha cz e₀).symm)
  have h₂eq : c₂ = ringedToposCompWhiskerSecondIso zg sf :=
    Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq _ _
      (hc₂α.trans (ringedToposCompWhiskerSecondIso_alpha zg sf).symm)
  have h₃eq : c₃ = ringedToposCompWhiskerFirstIso sg if' :=
    Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq _ _
      (hc₃α.trans (ringedToposCompWhiskerFirstIso_alpha sg if').symm)
  have h₄eq : c₄ = ringedToposCompWhiskerSecondIso e₂ ci :=
    Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq _ _
      (hc₄α.trans (ringedToposCompWhiskerSecondIso_alpha e₂ ci).symm)
  subst h₁eq; subst h₂eq; subst h₃eq; subst h₄eq
  have hW₁ := congrArg (fun i => i.hom.app M) hc₁
  have hW₂ := congrArg (fun i => i.hom.app M) hc₂
  have hW₃ := congrArg (fun i => i.hom.app M) hc₃
  have hW₄ := congrArg (fun i => i.hom.app M) hc₄
  have hA₁ := congrArg (fun i => i.hom.app M) (Sheaf.modulePullback_coherence.2.2.1 zg zf e₀)
  have hA₂ := congrArg (fun i => i.hom.app M) (Sheaf.modulePullback_coherence.2.2.1 zg e₁ if')
  have hA₃ := congrArg (fun i => i.hom.app M) (Sheaf.modulePullback_coherence.2.2.1 e₂ ig if')
  have hHs := congrArg (fun i => (Sheaf.modulePullbackTwoIso.{u + 1} i).hom.app M) hs
  rw [mpTwoIso_trans', mpTwoIso_trans', mpTwoIso_trans', mpTwoIso_trans', mpTwoIso_trans',
    mpTwoIso_trans'] at hHs
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.comp_id] at hW₁ hW₂ hW₃ hW₄ hA₁ hA₂ hA₃ hHs
  have hA₂' : (Sheaf.modulePullbackTwoIso.{u + 1}
        (ringedToposIsoSymm (Sheaf.RingedToposMorphism.associator zg e₁ if'))).hom.app M ≫
      (Sheaf.modulePullbackCompIso.{u + 1}
        (Sheaf.RingedToposMorphism.comp zg e₁) if').hom.app M =
    (Sheaf.modulePullbackCompIso.{u + 1} zg
        (Sheaf.RingedToposMorphism.comp e₁ if')).hom.app M ≫
      (Sheaf.modulePullbackCompIso.{u + 1} e₁ if').hom.app
        ((Sheaf.modulePullback.{u + 1} _ _ zg).obj M) ≫
        (Sheaf.modulePullback.{u + 1} _ _ if').map
          ((Sheaf.modulePullbackCompIso.{u + 1} zg e₁).inv.app M) := by
    apply (cancel_epi ((Sheaf.modulePullbackTwoIso.{u + 1}
      (Sheaf.RingedToposMorphism.associator zg e₁ if')).hom.app M)).mp
    rw [reassoc_of% twoIso_hom_app_comp_symm (Sheaf.RingedToposMorphism.associator zg e₁ if') M,
      reassoc_of% hA₂]
    simp only [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  have hA₁' : (Sheaf.modulePullbackTwoIso.{u + 1}
        (Sheaf.RingedToposMorphism.associator zg zf e₀)).hom.app M ≫
      (Sheaf.modulePullbackCompIso.{u + 1} zg
        (Sheaf.RingedToposMorphism.comp zf e₀)).hom.app M =
    (Sheaf.modulePullbackCompIso.{u + 1}
        (Sheaf.RingedToposMorphism.comp zg zf) e₀).hom.app M ≫
      (Sheaf.modulePullback.{u + 1} _ _ e₀).map
        ((Sheaf.modulePullbackCompIso.{u + 1} zg zf).hom.app M) ≫
        (Sheaf.modulePullbackCompIso.{u + 1} zf e₀).inv.app
          ((Sheaf.modulePullback.{u + 1} _ _ zg).obj M) := by
    apply (cancel_mono ((Sheaf.modulePullbackCompIso.{u + 1} zf e₀).hom.app
      ((Sheaf.modulePullback.{u + 1} _ _ zg).obj M))).mp
    simp only [Category.assoc]
    rw [hA₁, Iso.inv_hom_id_app]
    exact (Category.comp_id _).symm
  simp only [squareComparison, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hW₄, reassoc_of% hHs, hA₃, reassoc_of% hW₃, reassoc_of% hA₂',
    reassoc_of% hW₂, reassoc_of% hA₁', reassoc_of% hW₁]
  rw [Iso.inv_hom_id_app_assoc]

open HodgeAtoms.SchemeEtaleZariski AlgebraicGeometry in
/-- Any two invertible 2-cells between the two composites of the Zariski-étale
square of a pasted scheme morphism agree, by transport to the subsingleton
square of the composite. -/
private theorem zariskiEtaleSquare_iso_eq {T₀ T₁ T₂ : Scheme.{u}} (f : T₀ ⟶ T₁)
    (g : T₁ ⟶ T₂)
    (hEq : inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g))
        (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀) =
      inducedEtaleRingedToposMorphism ((schemeStackMap f).vcomp (schemeStackMap g))
        (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀))
    (x y : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))
        (etaleZariskiRingedToposMorphism T₀))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂)
        (Sheaf.RingedToposMorphism.comp
          (inducedEtaleRingedToposMorphism (schemeStackMap g)
            (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁))
          (inducedEtaleRingedToposMorphism (schemeStackMap f)
            (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))) :
    x = y := by
  haveI : Subsingleton (Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))
        (etaleZariskiRingedToposMorphism T₀))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂)
        (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g))
          (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀)))) :=
    zariskiEtaleSquare_subsingleton (f ≫ g)
  have hxy := Subsingleton.elim
    (x.trans (ringedToposIsoSymm (ringedToposCompWhiskerSecondIso
      (etaleZariskiRingedToposMorphism T₂)
      ((ringedToposIsoOfEq hEq).trans
        (etaleRingedToposCompositionIso (schemeStackMap g) (schemeStackMap f)
          (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)
          (schemeStack_isDeligneMumford T₀))))))
    (y.trans (ringedToposIsoSymm (ringedToposCompWhiskerSecondIso
      (etaleZariskiRingedToposMorphism T₂)
      ((ringedToposIsoOfEq hEq).trans
        (etaleRingedToposCompositionIso (schemeStackMap g) (schemeStackMap f)
          (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)
          (schemeStack_isDeligneMumford T₀))))))
  apply Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq
  have hα := congrArg (fun i => i.toGeometricIso.alpha) hxy
  rw [Sheaf.RingedToposMorphism.Iso.trans_alpha, Sheaf.RingedToposMorphism.Iso.trans_alpha] at hα
  apply CategoryTheory.Iso.ext
  apply NatTrans.ext
  funext X
  have hX := congrArg (fun i => i.hom.app X) hα
  rw [Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app] at hX
  exact (cancel_mono _).mp hX

open HodgeAtoms.SchemeEtaleZariski AlgebraicGeometry in
/-- The two-cell comparison of the transport 2-cell along an equality of
induced etale morphisms, followed by the composition comparison, is the
projection-bundle composition identification. -/
private theorem twoIso_ringedToposIsoOfEq_comp_app {T₀ T₁ T₂ : Scheme.{u}} (f : T₀ ⟶ T₁)
    (g : T₁ ⟶ T₂)
    (hEq : inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g))
        (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀) =
      inducedEtaleRingedToposMorphism ((schemeStackMap f).vcomp (schemeStackMap g))
        (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀))
    (Y : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T₂).1)) :
    (Sheaf.modulePullbackTwoIso.{u + 1} (ringedToposIsoOfEq hEq)).hom.app
        ((Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₂)).obj Y) ≫
      (Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposCompositionIso (schemeStackMap g) (schemeStackMap f)
          (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)
          (schemeStack_isDeligneMumford T₀))).hom.app
        ((Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₂)).obj Y) ≫
      (Sheaf.modulePullbackCompIso.{u + 1}
        (inducedEtaleRingedToposMorphism (schemeStackMap g)
          (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁))
        (inducedEtaleRingedToposMorphism (schemeStackMap f)
          (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))).hom.app
        ((Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₂)).obj Y) =
    (projectiveBundleInducedEtaleCompIso f g).hom.app
      ((Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₂)).obj Y) := by
  have hTwoCi1 := Sheaf.modulePullbackTwoIso_eq_transport hEq
  rw [projectiveBundleInducedEtaleCompIso, Iso.trans_hom, NatTrans.comp_app, Iso.trans_hom,
    NatTrans.comp_app]
  exact congrArg (fun i => i.hom.app _ ≫
    (Sheaf.modulePullbackTwoIso.{u + 1}
      (etaleRingedToposCompositionIso (schemeStackMap g) (schemeStackMap f)
        (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)
        (schemeStack_isDeligneMumford T₀))).hom.app _ ≫
    (Sheaf.modulePullbackCompIso.{u + 1}
      (inducedEtaleRingedToposMorphism (schemeStackMap g)
        (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁))
      (inducedEtaleRingedToposMorphism (schemeStackMap f)
        (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))).hom.app _)
    hTwoCi1

open HodgeAtoms.SchemeEtaleZariski AlgebraicGeometry in
/-- The tail of the base-change comparison along a composite: the inverse
composition comparison, the square comparison, and the projection-bundle
composition identification together equal the pasted square comparison. -/
private theorem normalChartEtaleModulePullbackComparison_tail {T₀ T₁ T₂ : Scheme.{u}}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) (M : T₂.Modules)
    (z : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)))
    (hEq : inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g))
        (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀) =
      inducedEtaleRingedToposMorphism ((schemeStackMap f).vcomp (schemeStackMap g))
        (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀)) :
    (Sheaf.modulePullbackCompIso.{u + 1}
        (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))
        (etaleZariskiRingedToposMorphism T₀)).inv.app ((nativeZariskiModuleLift T₂).obj M) ≫
      (Sheaf.modulePullbackTwoIso.{u + 1}
        (schemeEtaleZariskiRingedSquare (f ≫ g)).choose).hom.app
        ((nativeZariskiModuleLift T₂).obj M) ≫
      (Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism T₂)
        (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g))
          (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀))).hom.app
        ((nativeZariskiModuleLift T₂).obj M) ≫
      (projectiveBundleInducedEtaleCompIso f g).hom.app
        ((Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₂)).obj
          ((nativeZariskiModuleLift T₂).obj M)) =
    (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₀)).map
        ((Sheaf.modulePullbackTwoIso.{u + 1} z).hom.app ((nativeZariskiModuleLift T₂).obj M) ≫
          (Sheaf.modulePullbackCompIso.{u + 1} (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
            (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).hom.app
            ((nativeZariskiModuleLift T₂).obj M)) ≫
      squareComparison (schemeEtaleZariskiRingedSquare f).choose
        ((Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
          ((nativeZariskiModuleLift T₂).obj M)) ≫
      (Sheaf.modulePullback.{u + 1} _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap f)
          (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))).map
        (squareComparison (schemeEtaleZariskiRingedSquare g).choose
          ((nativeZariskiModuleLift T₂).obj M)) := by
  have hTwoCi1 := Sheaf.modulePullbackTwoIso_eq_transport hEq
  have hpaste := squareComparison_paste
    (zg := zariskiLiftedRingedToposMorphism.{u, u + 1} g)
    (zf := zariskiLiftedRingedToposMorphism.{u, u + 1} f)
    (zgf := zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))
    (e₀ := etaleZariskiRingedToposMorphism T₀) (e₁ := etaleZariskiRingedToposMorphism T₁)
    (e₂ := etaleZariskiRingedToposMorphism T₂)
    (ig := inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁))
    (if' := inducedEtaleRingedToposMorphism (schemeStackMap f)
      (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))
    (igf := inducedEtaleRingedToposMorphism ((schemeStackMap f).vcomp (schemeStackMap g))
      (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀))
    (sg := (schemeEtaleZariskiRingedSquare g).choose)
    (sf := (schemeEtaleZariskiRingedSquare f).choose)
    (sgf := (schemeEtaleZariskiRingedSquare (f ≫ g)).choose.trans
      (ringedToposCompWhiskerSecondIso (etaleZariskiRingedToposMorphism T₂)
        (ringedToposIsoOfEq hEq)))
    (cz := z)
    (ci := etaleRingedToposCompositionIso (schemeStackMap g) (schemeStackMap f)
      (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)
      (schemeStack_isDeligneMumford T₀))
    (hs := zariskiEtaleSquare_iso_eq f g hEq _ _) ((nativeZariskiModuleLift T₂).obj M)
  obtain ⟨c₄, hc₄α, hc₄⟩ := (Sheaf.modulePullback_coherence.2.2.2.2
    (etaleZariskiRingedToposMorphism T₂) (etaleZariskiRingedToposMorphism T₂)
    (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g))
      (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀))
    (inducedEtaleRingedToposMorphism ((schemeStackMap f).vcomp (schemeStackMap g))
      (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀))).2
    (ringedToposIsoOfEq hEq)
  have h₄eq : c₄ = ringedToposCompWhiskerSecondIso (etaleZariskiRingedToposMorphism T₂)
      (ringedToposIsoOfEq hEq) :=
    Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq _ _
      (hc₄α.trans (ringedToposCompWhiskerSecondIso_alpha _ _).symm)
  subst h₄eq
  have hW₄' := congrArg (fun i => i.hom.app ((nativeZariskiModuleLift T₂).obj M)) hc₄
  rw [Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app] at hW₄'
  have hProjR := twoIso_ringedToposIsoOfEq_comp_app f g hEq ((nativeZariskiModuleLift T₂).obj M)
  rw [← hpaste, squareComparison, mpTwoIso_trans', Iso.trans_hom, NatTrans.comp_app,
    Category.assoc, Category.assoc, Category.assoc]
  rw [reassoc_of% hW₄']
  exact congrArg (fun t => (Sheaf.modulePullbackCompIso.{u + 1}
        (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))
        (etaleZariskiRingedToposMorphism T₀)).inv.app ((nativeZariskiModuleLift T₂).obj M) ≫
      (Sheaf.modulePullbackTwoIso.{u + 1}
        (schemeEtaleZariskiRingedSquare (f ≫ g)).choose).hom.app
        ((nativeZariskiModuleLift T₂).obj M) ≫
      (Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism T₂)
        (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g))
          (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀))).hom.app
        ((nativeZariskiModuleLift T₂).obj M) ≫ t) hProjR |>.symm

open HodgeAtoms.SchemeEtaleZariski AlgebraicGeometry in
/-- Cancellation of the inverse z-comparison against the z-comparison under
the etale pullback. -/
private theorem normalChartEtaleModulePullbackComparison_cancel {T₀ T₁ T₂ : Scheme.{u}}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) (M : T₂.Modules)
    (z : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f))) :
    (Sheaf.modulePullback.{u + 1} _ _
        (etaleZariskiRingedToposMorphism T₀)).map
        ((Sheaf.modulePullbackCompIso.{u + 1} (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).inv.app
          ((nativeZariskiModuleLift T₂).obj M)) ≫
      (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₀)).map
        ((Sheaf.modulePullbackTwoIso.{u + 1} z).inv.app ((nativeZariskiModuleLift T₂).obj M)) ≫
      (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₀)).map
        ((Sheaf.modulePullbackTwoIso.{u + 1} z).hom.app ((nativeZariskiModuleLift T₂).obj M) ≫
          (Sheaf.modulePullbackCompIso.{u + 1} (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
            (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).hom.app
            ((nativeZariskiModuleLift T₂).obj M)) = 𝟙 _ := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  have hin : (Sheaf.modulePullbackCompIso.{u + 1}
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).inv.app
        ((nativeZariskiModuleLift T₂).obj M) ≫
      (Sheaf.modulePullbackTwoIso.{u + 1} z).inv.app ((nativeZariskiModuleLift T₂).obj M) ≫
      ((Sheaf.modulePullbackTwoIso.{u + 1} z).hom.app ((nativeZariskiModuleLift T₂).obj M) ≫
        (Sheaf.modulePullbackCompIso.{u + 1} (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).hom.app
          ((nativeZariskiModuleLift T₂).obj M)) = 𝟙 _ := by
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app,
      Category.comp_id, Category.id_comp]
  rw [hin]
  exact CategoryTheory.Functor.map_id _ _

open HodgeAtoms.SchemeEtaleZariski AlgebraicGeometry in
/-- Expansion of the base-change comparison along a composite after composing
with the projection-bundle composition identification: the native
decompositions, the pasted square comparison, and the cancellation. -/
theorem normalChartEtaleModulePullbackComparison_expand {T₀ T₁ T₂ : Scheme.{u}}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) (M : T₂.Modules)
    (z : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)))
    (hEq : inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g))
        (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀) =
      inducedEtaleRingedToposMorphism ((schemeStackMap f).vcomp (schemeStackMap g))
        (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀)) :
    (normalChartEtaleModulePullbackComparison (f ≫ g)).hom.app M ≫
      (projectiveBundleInducedEtaleCompIso f g).hom.app
        ((Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₂)).obj
          ((nativeZariskiModuleLift T₂).obj M)) =
    (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₀)).map
        ((nativeZariskiModuleLift T₀).map ((Scheme.Modules.pullbackComp f g).inv.app M)) ≫
      (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₀)).map
        ((asIso (nativeZariskiLift_pullback f)).inv.app ((Scheme.Modules.pullback g).obj M)) ≫
      (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₀)).map
        ((Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).map
          ((asIso (nativeZariskiLift_pullback g)).inv.app M)) ≫
      squareComparison (schemeEtaleZariskiRingedSquare f).choose
        ((Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
          ((nativeZariskiModuleLift T₂).obj M)) ≫
      (Sheaf.modulePullback.{u + 1} _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap f)
          (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))).map
        (squareComparison (schemeEtaleZariskiRingedSquare g).choose
          ((nativeZariskiModuleLift T₂).obj M)) := by
  have hTail := normalChartEtaleModulePullbackComparison_tail f g M z hEq
  have hCancel := normalChartEtaleModulePullbackComparison_cancel f g M z
  rw [normalChartEtaleModulePullbackComparison_hom_app_rfl (f ≫ g) M,
    asIso_nativeZariskiLift_pullback_inv_app_comp f g z M]
  simp only [normalChartEtaleModule, Functor.comp_obj]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  conv_lhs =>
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc]
  rw [hTail, reassoc_of% hCancel]

open HodgeAtoms.SchemeEtaleZariski AlgebraicGeometry in
/-- The base-change comparison at a module: the native Zariski comparison, then the comparison
attached to the square of the etale and Zariski morphisms. -/
theorem normalChartEtaleModulePullbackComparison_hom_app {T' T : Scheme.{u}}
    (g : T' ⟶ T) (M : T.Modules) :
    (normalChartEtaleModulePullbackComparison g).hom.app M =
      (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T')).map
          ((asIso (nativeZariskiLift_pullback g)).inv.app M) ≫
        squareComparison (schemeEtaleZariskiRingedSquare g).choose
          ((nativeZariskiModuleLift T).obj M) :=
  normalChartEtaleModulePullbackComparison_hom_app_rfl g M

end HodgeAtoms.Stack
