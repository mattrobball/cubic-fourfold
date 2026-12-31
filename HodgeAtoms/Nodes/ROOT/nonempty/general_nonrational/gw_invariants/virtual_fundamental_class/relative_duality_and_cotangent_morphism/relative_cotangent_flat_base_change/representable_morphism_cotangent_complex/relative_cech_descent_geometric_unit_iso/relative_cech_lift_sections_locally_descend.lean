module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_lift_sections_split
import Mathlib.CategoryTheory.Sites.Sheafification

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

universe u

/-- Maps on the Čech nerve from a pulled back étale representable to a pulled
back sheaf come from sections locally for the small étale topology. -/
@[blueprint "relative_cech_lift_sections_locally_descend"]
theorem relativeCechLiftSectionsLocallyDescend
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))) :
    let L := (relativeCotangentAugmentation hS f hf a hX).geometric.L
    let Y := yoneda ⋙ presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))
    ∀ V (b : L.obj (Y.obj V) ⟶ L.obj F), ∃ T : Sieve V,
      T ∈ etaleTopology X.toSchPseudofunctor V ∧
      ∀ ⦃W⦄ (j : W ⟶ V), T j → ∃ t : Y.obj W ⟶ F, L.map t = L.map (Y.map j) ≫ b := by
  intro L Y
  let ε := relativeCotangentAugmentation hS f hf a hX
  let J := etaleTopology X.toSchPseudofunctor
  let adj := ε.geometric.adj
  let R := ε.geometric.R
  let e := relativeCechLiftIdentification hS f hf a hX
  let eW : ∀ W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      (Y.obj W ⟶ F) ≃ F.obj.obj (op W) :=
    fun W => ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj W) F).trans
      yonedaEquiv
  let tr : ∀ W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      (R.obj (L.obj F)).obj.obj (op W) ≃ (L.obj (Y.obj W) ⟶ L.obj F) :=
    fun W => ((adj.homEquiv (Y.obj W) (L.obj F)).trans
      (((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj W)
        (R.obj (L.obj F))).trans yonedaEquiv)).symm
  let η := adj.unit.app F
  intro V b
  obtain ⟨T, hT, hW⟩ := relativeCechSplitLifts hS f hf a hX V
  refine ⟨T, hT, ?_⟩
  intro W j hj
  obtain ⟨U, E, p, d₀, d₁, σ, -, -, hfac, hedge, hpb, hσ⟩ := hW j hj
  have hw : 𝟙 U.obj.left ≫ p.liftedMap = (p.liftedMap ≫ σ) ≫ p.liftedMap := by
    rw [Category.id_comp, Category.assoc, hσ, Category.comp_id]
  let g := hpb.lift (𝟙 U.obj.left) (p.liftedMap ≫ σ) hw
  have hg0 : g ≫ d₀.hom.left = 𝟙 U.obj.left := hpb.lift_fst _ _ hw
  have hg1 : g ≫ d₁.hom.left = p.liftedMap ≫ σ := hpb.lift_snd _ _ hw
  let fam : (R.obj (L.obj F)).obj.obj (op W) →
      (relativeCechEtalePullbackRepresentable hS f hf a W ⟶ (L.obj F).obj) :=
    fun z => (e W).inv ≫ (tr W z).hom
  let ev : (R.obj (L.obj F)).obj.obj (op W) → (L.obj F).obj.obj (op U) :=
    fun z => (fam z).app (op U) p
  let pb : F.obj.obj (op W) → (L.obj F).obj.obj (op U) :=
    fun x => ev (η.hom.app (op W) x)
  have hC1 : ∃ (s : (L.obj F).obj.obj (op U) → F.obj.obj (op W))
      (r : (L.obj F).obj.obj (op E) → (L.obj F).obj.obj (op U)),
      (∀ x, s (pb x) = x) ∧ (∀ y, r ((L.obj F).obj.map d₀.op y) = y) ∧
        (∀ y, r ((L.obj F).obj.map d₁.op y) = pb (s y)) :=
    relativeCechLiftSectionsSplit hS f hf a hX F W U E p d₀ d₁ σ g hσ hg0 hg1 hedge
  obtain ⟨s, r, hs, hr0, hr1⟩ := hC1
  let φ : L.obj (Y.obj W) ⟶ L.obj F := L.map (Y.map j) ≫ b
  let zW : (R.obj (L.obj F)).obj.obj (op W) := (tr W).symm φ
  have hev : Function.Injective ev := by
    intro z z' hz
    apply (tr W).injective
    apply ObjectProperty.hom_ext
    apply (cancel_epi (e W).inv).mp
    change fam z = fam z'
    ext C l
    obtain ⟨k, hk⟩ := hfac C.unop l
    rw [← hk]
    exact ((fam z).naturality_apply k.op p).trans
      ((congrArg ((L.obj F).obj.map k.op) hz).trans ((fam z').naturality_apply k.op p).symm)
  have htr : ∀ ξ : F.obj.obj (op W), tr W (η.hom.app (op W) ξ) = L.map ((eW W).symm ξ) := by
    intro ξ
    apply (adj.homEquiv (Y.obj W) (L.obj F)).injective
    have h1 : adj.homEquiv (Y.obj W) (L.obj F) (tr W (η.hom.app (op W) ξ)) =
        ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj W)
          (R.obj (L.obj F))).symm (yonedaEquiv.symm (η.hom.app (op W) ξ)) := by
      show adj.homEquiv (Y.obj W) (L.obj F)
          ((adj.homEquiv (Y.obj W) (L.obj F)).symm
            (((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj W)
              (R.obj (L.obj F))).symm (yonedaEquiv.symm (η.hom.app (op W) ξ)))) = _
      rw [Equiv.apply_symm_apply]
    have h2 : adj.homEquiv (Y.obj W) (L.obj F) (L.map ((eW W).symm ξ)) =
        (eW W).symm ξ ≫ η := by
      rw [Adjunction.homEquiv_unit]
      exact (adj.unit.naturality _).symm
    rw [h1, h2]
    have hcomp : ∀ ga : yoneda.obj W ⟶ F.obj,
        η.hom.app (op W) (yonedaEquiv ga) = yonedaEquiv (ga ≫ η.hom) := by
      intro ga
      simp [yonedaEquiv, NatTrans.comp_app]
    have hg : ξ =
        yonedaEquiv (((sheafificationAdjunction J (Type (u + 1))).homEquiv
          (yoneda.obj W) F) ((eW W).symm ξ)) :=
      (Equiv.apply_symm_apply (eW W) ξ).symm
    have h3 : yonedaEquiv.symm (η.hom.app (op W) ξ) =
        ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj W) F)
          ((eW W).symm ξ) ≫ η.hom := by
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← hcomp]
      exact congrArg (η.hom.app (op W)) (Equiv.apply_symm_apply (eW W) ξ).symm
    rw [h3]
    have h4 := (sheafificationAdjunction J (Type (u + 1))).homEquiv_naturality_right
      (X := yoneda.obj W) ((eW W).symm ξ) η
    have h5 : ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj W) F)
          ((eW W).symm ξ) ≫ η.hom =
        ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj W)
          (R.obj (L.obj F))) ((eW W).symm ξ ≫ η) := h4.symm
    rw [h5]
    exact Equiv.symm_apply_apply _ _
  let x : F.obj.obj (op W) := s (ev zW)
  let t : Y.obj W ⟶ F := (eW W).symm x
  refine ⟨t, ?_⟩
  have hm : (L.obj F).obj.map d₀.op (ev zW) = (L.obj F).obj.map d₁.op (ev zW) :=
    ((fam zW).naturality_apply d₀.op p).symm.trans
      ((congrArg ((fam zW).app (op E)) hedge).trans ((fam zW).naturality_apply d₁.op p))
  have hpb_eq : pb (s (ev zW)) = ev zW :=
    (hr1 (ev zW)).symm.trans ((congrArg r hm.symm).trans (hr0 (ev zW)))
  have hη : η.hom.app (op W) x = zW := hev hpb_eq
  have hfin : L.map t = φ := by
    show L.map ((eW W).symm x) = φ
    rw [← htr x, hη]
    exact Equiv.apply_symm_apply (tr W) φ
  exact hfin

end HodgeAtoms.Stack
