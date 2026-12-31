module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility

public section

namespace HodgeAtoms

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

section Squares

variable {A : Type*} [Category* A]

/-- Two comparison squares side by side form a comparison square. -/
theorem comparisonSquare_trans {X₁ X₂ X₃ Y₁ Y₂ Y₃ : A} {t : X₁ ≅ X₂} {t' : X₂ ≅ X₃}
    {s : Y₁ ⟶ Y₂} {s' : Y₂ ⟶ Y₃} {c₁ : X₁ ⟶ Y₁} {c₂ : X₂ ⟶ Y₂} {c₃ : X₃ ⟶ Y₃}
    (h : t.hom ≫ c₂ = c₁ ≫ s) (h' : t'.hom ≫ c₃ = c₂ ≫ s') :
    (t ≪≫ t').hom ≫ c₃ = c₁ ≫ s ≫ s' := by
  rw [Iso.trans_hom, Category.assoc, h', reassoc_of% h]

/-- A comparison square read backwards is a comparison square. -/
theorem comparisonSquare_symm {X₁ X₂ Y₁ Y₂ : A} {t : X₁ ≅ X₂} {s : Y₁ ⟶ Y₂} {r : Y₂ ⟶ Y₁}
    {c₁ : X₁ ⟶ Y₁} {c₂ : X₂ ⟶ Y₂} (h : t.hom ≫ c₂ = c₁ ≫ s) (hr : s ≫ r = 𝟙 _) :
    t.symm.hom ≫ c₁ = c₂ ≫ r := by
  rw [Iso.symm_hom, Iso.inv_comp_eq, reassoc_of% h, hr, Category.comp_id]

/-- Two sides of a triangle of isomorphisms and an isomorphism between their bases, each compatible
with comparison maps, assemble to a comparison square. -/
theorem comparisonSquare_three {P U V R P' U' V' R' : A} {s₁ : U ≅ P} {s₂ : U ≅ V} {s₃ : V ≅ R}
    {cP : P ⟶ P'} {cU : U ⟶ U'} {cV : V ⟶ V'} {cR : R ⟶ R'} {a : U' ⟶ P'} {a' : P' ⟶ U'}
    {b : U' ⟶ V'} {d : V' ⟶ R'} (h₁ : s₁.hom ≫ cP = cU ≫ a) (ha : a ≫ a' = 𝟙 _)
    (h₂ : s₂.hom ≫ cV = cU ≫ b) (h₃ : s₃.hom ≫ cR = cV ≫ d) :
    (s₁.symm ≪≫ s₂ ≪≫ s₃).hom ≫ cR = cP ≫ a' ≫ b ≫ d :=
  comparisonSquare_trans (comparisonSquare_symm h₁ ha) (comparisonSquare_trans h₂ h₃)

end Squares

/-- Restricting along a map of squares an isomorphism of derived pullbacks that is computed by a
map of termwise pullbacks gives an isomorphism computed by the restricted map. -/
theorem restrictedComparison {CX CF CT CU DX DF DT DU : Type*} [Category* CX] [Category* CF]
    [Category* CT] [Category* CU] [Category* DX] [Category* DF] [Category* DT] [Category* DU]
    {QX : CX ⥤ DX} {QF : CF ⥤ DF} {QT : CT ⥤ DT} {QU : CU ⥤ DU}
    {I : CX ⥤ CF} {P A : CX ⥤ CT} {P' A' : CF ⥤ CU} {H : CT ⥤ CU}
    {LI : DX ⥤ DF} {LP LA : DX ⥤ DT} {LP' LA' : DF ⥤ DU} {LH : DT ⥤ DU}
    (cI : QX ⋙ LI ⟶ I ⋙ QF) (cP : QX ⋙ LP ⟶ P ⋙ QT) (cA : QX ⋙ LA ⟶ A ⋙ QT)
    (cP' : QF ⋙ LP' ⟶ P' ⋙ QU) (cA' : QF ⋙ LA' ⟶ A' ⋙ QU) (cH : QT ⋙ LH ⟶ H ⋙ QU) (K : CX)
    (τb : LP'.obj (LI.obj (QX.obj K)) ≅ LH.obj (LP.obj (QX.obj K)))
    (τa : LA'.obj (LI.obj (QX.obj K)) ≅ LH.obj (LA.obj (QX.obj K)))
    (σb : P'.obj (I.obj K) ⟶ H.obj (P.obj K)) (σa : A'.obj (I.obj K) ⟶ H.obj (A.obj K))
    (ρa : H.obj (A.obj K) ⟶ A'.obj (I.obj K)) (hρ : σa ≫ ρa = 𝟙 _)
    (hb : τb.hom ≫ LH.map (cP.app K) ≫ cH.app (P.obj K) =
      (LP'.map (cI.app K) ≫ cP'.app (I.obj K)) ≫ QU.map σb)
    (ha : τa.hom ≫ LH.map (cA.app K) ≫ cH.app (A.obj K) =
      (LA'.map (cI.app K) ≫ cA'.app (I.obj K)) ≫ QU.map σa)
    (δ : LP.obj (QX.obj K) ≅ LA.obj (QX.obj K)) (m : P.obj K ⟶ A.obj K)
    (hm : δ.hom ≫ cA.app K = cP.app K ≫ QT.map m)
    (e : QF.obj (I.obj K) ≅ LI.obj (QX.obj K)) (he : e.inv = cI.app K) :
    LP'.map e.hom ≫ (τb ≪≫ LH.mapIso δ ≪≫ τa.symm).hom ≫ LA'.map e.inv ≫ cA'.app (I.obj K) =
      cP'.app (I.obj K) ≫ QU.map (σb ≫ H.map m ≫ ρa) := by
  have hH : (LH.mapIso δ).hom ≫ LH.map (cA.app K) ≫ cH.app (A.obj K) =
      (LH.map (cP.app K) ≫ cH.app (P.obj K)) ≫ QU.map (H.map m) := by
    have hn : LH.map (QT.map m) ≫ cH.app (A.obj K) = cH.app (P.obj K) ≫ QU.map (H.map m) :=
      cH.naturality m
    rw [Functor.mapIso_hom, ← LH.map_comp_assoc, hm, LH.map_comp, Category.assoc, hn,
      Category.assoc]
  have hr : QU.map σa ≫ QU.map ρa = 𝟙 _ := by rw [← QU.map_comp, hρ, QU.map_id]
  have h := comparisonSquare_trans hb (comparisonSquare_trans hH (comparisonSquare_symm ha hr))
  rw [he, h, ← he, Category.assoc, ← LP'.map_comp_assoc, e.hom_inv_id, LP'.map_id,
    Category.id_comp, QU.map_comp, QU.map_comp]

/-- The termwise map of a composite of isomorphisms of additive functors. -/
theorem mapHomologicalComplex_trans_app {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] {F G H : A ⥤ B} [F.Additive] [G.Additive] [H.Additive]
    (a : F ≅ G) (b : G ≅ H) (K : CochainComplex A ℤ) :
    (NatIso.mapHomologicalComplex (a ≪≫ b) (ComplexShape.up ℤ)).hom.app K =
      (NatIso.mapHomologicalComplex a (ComplexShape.up ℤ)).hom.app K ≫
        (NatIso.mapHomologicalComplex b (ComplexShape.up ℤ)).hom.app K := by
  ext n
  rfl

/-- The termwise map of an isomorphism of additive functors, followed by that of its inverse. -/
theorem mapHomologicalComplex_symm_app {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] {F G : A ⥤ B} [F.Additive] [G.Additive]
    (a : F ≅ G) (K : CochainComplex A ℤ) :
    (NatIso.mapHomologicalComplex a (ComplexShape.up ℤ)).hom.app K ≫
        (NatIso.mapHomologicalComplex a.symm (ComplexShape.up ℤ)).hom.app K = 𝟙 _ := by
  ext n
  exact a.hom_inv_id_app (K.X n)

section Topoi

variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {T : Sheaf J' CommRingCat.{w}} {U : Sheaf K' CommRingCat.{w}}

variable
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf U))]

/-- Pullback of modules along a morphism of ringed topoi is additive. -/
local instance pullbackAdditive (φ : RingedToposMorphism R S) : (modulePullback R S φ).Additive :=
  (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose

/-- Pullback of modules along a morphism of ringed topoi has a total left derived functor. -/
local instance pullbackDerivable (φ : RingedToposMorphism R S) :
    ((modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
  (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose_spec.2

/-- The comparison of the derived pullback along a morphism isomorphic to a composite with the
successive derived pullbacks is computed by the comparison of the termwise pullbacks. -/
theorem pullbackComposite_cochain
    {i : RingedToposMorphism R S} {q : RingedToposMorphism S U} {u : RingedToposMorphism R U}
    (e : RingedToposMorphism.Iso u (i.comp q))
    (t : ringedToposTotalLeftPullback R U u ≅
      ringedToposTotalLeftPullback R S i ⋙ ringedToposTotalLeftPullback S U q)
    (ht : t = totalPullbackTwoMorphismComparison.{w} e ≪≫ totalPullbackCompositionComparison.{w} i q)
    (s : modulePullback R U u ≅ modulePullback R S i ⋙ modulePullback S U q)
    (hs : s = modulePullbackTwoIso.{w} e ≪≫ modulePullbackCompIso.{w} i q)
    (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    t.hom.app (DerivedCategory.Q.obj X) ≫
        (ringedToposTotalLeftPullback S U q).map ((ringedToposPullbackCochainComparison R S i).app X) ≫
        (ringedToposPullbackCochainComparison S U q).app
          (((modulePullback R S i).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) =
      (ringedToposPullbackCochainComparison R U u).app X ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex s (ComplexShape.up ℤ)).hom.app X) := by
  subst ht hs
  rw [mapHomologicalComplex_trans_app, DerivedCategory.Q.map_comp]
  exact comparisonSquare_trans
    (t := (totalPullbackTwoMorphismComparison.{w} e).app (DerivedCategory.Q.obj X))
    (t' := (totalPullbackCompositionComparison.{w} i q).app (DerivedCategory.Q.obj X))
    (ringedToposCochainComparison_twoIso e X) (ringedToposCochainComparison_comp i q X)

/-- The restriction along a map of squares of an isomorphism of derived pullbacks computed by a
map of termwise pullbacks is computed by the restricted termwise map, read through the comparison
of the derived and the termwise restriction. -/
theorem restrictedPullbackComparison
    {i : RingedToposMorphism R S} {q b : RingedToposMorphism S U}
    {p a : RingedToposMorphism R T} {h : RingedToposMorphism T U}
    (σ : modulePullback R S i ⋙ modulePullback S U q ≅ modulePullback R T p ⋙ modulePullback T U h)
    (σ' : modulePullback R S i ⋙ modulePullback S U b ≅ modulePullback R T a ⋙ modulePullback T U h)
    (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (τ : (ringedToposTotalLeftPullback S U q).obj
        ((ringedToposTotalLeftPullback R S i).obj (DerivedCategory.Q.obj X)) ≅
      (ringedToposTotalLeftPullback T U h).obj
        ((ringedToposTotalLeftPullback R T p).obj (DerivedCategory.Q.obj X)))
    (τ' : (ringedToposTotalLeftPullback S U b).obj
        ((ringedToposTotalLeftPullback R S i).obj (DerivedCategory.Q.obj X)) ≅
      (ringedToposTotalLeftPullback T U h).obj
        ((ringedToposTotalLeftPullback R T a).obj (DerivedCategory.Q.obj X)))
    (hb : τ.hom ≫
        (ringedToposTotalLeftPullback T U h).map ((ringedToposPullbackCochainComparison R T p).app X) ≫
        (ringedToposPullbackCochainComparison T U h).app
          (((modulePullback R T p).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) =
      ((ringedToposTotalLeftPullback S U q).map ((ringedToposPullbackCochainComparison R S i).app X) ≫
        (ringedToposPullbackCochainComparison S U q).app
          (((modulePullback R S i).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex σ (ComplexShape.up ℤ)).hom.app X))
    (ha : τ'.hom ≫
        (ringedToposTotalLeftPullback T U h).map ((ringedToposPullbackCochainComparison R T a).app X) ≫
        (ringedToposPullbackCochainComparison T U h).app
          (((modulePullback R T a).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) =
      ((ringedToposTotalLeftPullback S U b).map ((ringedToposPullbackCochainComparison R S i).app X) ≫
        (ringedToposPullbackCochainComparison S U b).app
          (((modulePullback R S i).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex σ' (ComplexShape.up ℤ)).hom.app X))
    (δ : (ringedToposTotalLeftPullback R T p).obj (DerivedCategory.Q.obj X) ≅
      (ringedToposTotalLeftPullback R T a).obj (DerivedCategory.Q.obj X))
    (m : ((modulePullback R T p).mapHomologicalComplex (ComplexShape.up ℤ)).obj X ⟶
      ((modulePullback R T a).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)
    (hm : δ.hom ≫ (ringedToposPullbackCochainComparison R T a).app X =
      (ringedToposPullbackCochainComparison R T p).app X ≫ DerivedCategory.Q.map m)
    (e : DerivedCategory.Q.obj
        (((modulePullback R S i).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≅
      (ringedToposTotalLeftPullback R S i).obj (DerivedCategory.Q.obj X))
    (he : e.inv = (ringedToposPullbackCochainComparison R S i).app X)
    (m' : ((modulePullback S U q).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((modulePullback R S i).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ⟶
      ((modulePullback S U b).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((modulePullback R S i).mapHomologicalComplex (ComplexShape.up ℤ)).obj X))
    (hm' : ∀ n, m'.f n = σ.hom.app (X.X n) ≫ (modulePullback T U h).map (m.f n) ≫
      σ'.inv.app (X.X n)) :
    (ringedToposTotalLeftPullback S U q).map e.hom ≫
        (τ ≪≫ (ringedToposTotalLeftPullback T U h).mapIso δ ≪≫
          τ'.symm).hom ≫
        (ringedToposTotalLeftPullback S U b).map e.inv ≫
        (ringedToposPullbackCochainComparison S U b).app
          (((modulePullback R S i).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) =
      (ringedToposPullbackCochainComparison S U q).app
          (((modulePullback R S i).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫
        DerivedCategory.Q.map m' := by
  have key := restrictedComparison
    (I := (modulePullback R S i).mapHomologicalComplex (ComplexShape.up ℤ))
    (P := (modulePullback R T p).mapHomologicalComplex (ComplexShape.up ℤ))
    (A := (modulePullback R T a).mapHomologicalComplex (ComplexShape.up ℤ))
    (P' := (modulePullback S U q).mapHomologicalComplex (ComplexShape.up ℤ))
    (A' := (modulePullback S U b).mapHomologicalComplex (ComplexShape.up ℤ))
    (H := (modulePullback T U h).mapHomologicalComplex (ComplexShape.up ℤ))
    (ringedToposPullbackCochainComparison R S i) (ringedToposPullbackCochainComparison R T p)
    (ringedToposPullbackCochainComparison R T a) (ringedToposPullbackCochainComparison S U q)
    (ringedToposPullbackCochainComparison S U b) (ringedToposPullbackCochainComparison T U h) X
    τ τ'
    ((NatIso.mapHomologicalComplex σ (ComplexShape.up ℤ)).hom.app X)
    ((NatIso.mapHomologicalComplex σ' (ComplexShape.up ℤ)).hom.app X)
    ((NatIso.mapHomologicalComplex σ'.symm (ComplexShape.up ℤ)).hom.app X)
    (mapHomologicalComplex_symm_app σ' X) hb ha δ m hm e he
  refine key.trans (congrArg (fun z => _ ≫ DerivedCategory.Q.map z) ?_)
  exact HomologicalComplex.hom_ext _ _ fun n => (hm' n).symm

end Topoi

end HodgeAtoms
