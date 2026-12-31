module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.etale_chart_cube_cells
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.Concepts.two_fibre_product_change_of_base_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement.relativeDmCotangentCommonRefinement_flatCartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

/-! # Étale charts of a square of Deligne–Mumford stacks which is étale over the fibre product -/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped CategoryTheory.Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Étale charts by schemes of the four corners of a 2-commutative square of stacks, with scheme
maps between the charts covering the four sides, such that the 2-cells over the sides paste to the
given 2-cell and the chart of the source corner is étale over the fibre product of the charts of
the two middle corners over the chart of the base. -/
structure EtaleChartCube {X S V U : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (v : StackInGroupoids.Hom V S) (ρX : StackInGroupoids.Hom U X)
    (ρV : StackInGroupoids.Hom U V)
    (σ : Iso (C := (U.toSchPseudofunctor ⟶ S.toSchPseudofunctor)) (ρX ≫ f) (ρV ≫ v)) where
  /-- The chart of the base. -/
  S₀ : Scheme.{u}
  /-- The chart of the base-change corner. -/
  V₀ : Scheme.{u}
  /-- The chart of the total space. -/
  X₀ : Scheme.{u}
  /-- The chart of the source corner. -/
  U₀ : Scheme.{u}
  aS : StackInGroupoids.Hom (schemeStack S₀) S
  aV : StackInGroupoids.Hom (schemeStack V₀) V
  aX : StackInGroupoids.Hom (schemeStack X₀) X
  aU : StackInGroupoids.Hom (schemeStack U₀) U
  etale_aS : IsRepresentableWith (HoldsViaSome @Etale) aS
  etale_aV : IsRepresentableWith (HoldsViaSome @Etale) aV
  etale_aX : IsRepresentableWith (HoldsViaSome @Etale) aX
  etale_aU : IsRepresentableWith (HoldsViaSome @Etale) aU
  surjective_aU : IsRepresentableWith (HoldsViaSome @Surjective) aU
  d : X₀ ⟶ S₀
  p : V₀ ⟶ S₀
  k : U₀ ⟶ X₀
  m : U₀ ⟶ V₀
  comm : k ≫ d = m ≫ p
  etale_lift : Etale (pullback.lift k m comm)
  cellX : Iso (C := ((schemeStack X₀).toSchPseudofunctor ⟶ S.toSchPseudofunctor))
    (aX ≫ f) (schemeStackMap d ≫ aS)
  cellV : Iso (C := ((schemeStack V₀).toSchPseudofunctor ⟶ S.toSchPseudofunctor))
    (aV ≫ v) (schemeStackMap p ≫ aS)
  cellUX : Iso (C := ((schemeStack U₀).toSchPseudofunctor ⟶ X.toSchPseudofunctor))
    (aU ≫ ρX) (schemeStackMap k ≫ aX)
  cellUV : Iso (C := ((schemeStack U₀).toSchPseudofunctor ⟶ V.toSchPseudofunctor))
    (aU ≫ ρV) (schemeStackMap m ≫ aV)
  coherence : ∀ (t : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (w : (schemeStack U₀).toSchPseudofunctor.obj t)
    (e : ((schemeStackMap d).app t).toFunctor.obj (((schemeStackMap k).app t).toFunctor.obj w) ⟶
      ((schemeStackMap p).app t).toFunctor.obj (((schemeStackMap m).app t).toFunctor.obj w)),
    (f.app t).toFunctor.map ((cellUX.hom.as.app t).toNatTrans.app w) ≫
      (cellX.hom.as.app t).toNatTrans.app (((schemeStackMap k).app t).toFunctor.obj w) ≫
      (aS.app t).toFunctor.map e =
    (σ.hom.as.app t).toNatTrans.app ((aU.app t).toFunctor.obj w) ≫
      (v.app t).toFunctor.map ((cellUV.hom.as.app t).toNatTrans.app w) ≫
      (cellV.hom.as.app t).toNatTrans.app (((schemeStackMap m).app t).toFunctor.obj w)

/-- Morphisms in a fibre of the stack of a scheme are unique. -/
private theorem schemeStack_hom_subsingleton (Z : Scheme.{u}) (t : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x y : (schemeStack Z).toSchPseudofunctor.obj t) (k l : x ⟶ y) : k = l :=
  Discrete.hom_eq (X := x.down) (Y := y.down)

/-- A morphism of schemes is determined by the induced morphism of stacks. -/
private theorem schemeStackMap_injective {Z W : Scheme.{u}} {k l : Z ⟶ W}
    (h : schemeStackMap k = schemeStackMap l) : k = l := by
  obtain ⟨g, hg, huniq⟩ := schemeStackHom_representation (schemeStackMap k)
  exact (huniq k rfl).trans (huniq l h).symm

set_option backward.isDefEq.respectTransparency false in
/-- An étale atlas by a scheme of a 2-fibre product `X ×_S S₀` with an étale chart `S₀` of `S`: it
lies over a morphism of schemes to `S₀`, and it is an étale chart of `X`. -/
theorem exists_fibreProduct_chart {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) {S₀ : Scheme.{u}}
    (aS : StackInGroupoids.Hom (schemeStack S₀) S)
    (hSE : IsRepresentableWith (HoldsViaSome @Etale) aS) :
    ∃ (X₀ : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack X₀) (twoFibreProductStack f aS))
      (d : X₀ ⟶ S₀), IsRepresentableWith (HoldsViaSome @Etale) a ∧
      IsRepresentableWith (HoldsViaSome @Surjective) a ∧
      a ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f aS = schemeStackMap d ∧
      IsRepresentableWith (HoldsViaSome @Etale)
        (a ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f aS) ∧
      (IsRepresentableWith (HoldsViaSome @Surjective) aS →
        IsRepresentableWith (HoldsViaSome @Surjective)
          (a ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f aS)) := by
  obtain ⟨X₀, a, haE, haS⟩ := (dmStackFibreProduct_isDeligneMumford f aS hX hS
    (schemeStack_isDeligneMumford S₀)).exists_etale_atlas
  obtain ⟨d, hd, -⟩ := schemeStackHom_representation
    (a ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f aS)
  have gX := fun T : Scheme.{u} => X.isGroupoid T
  have gS := fun T : Scheme.{u} => (schemeStack S₀).isGroupoid T
  exact ⟨X₀, a, d, haE, haS, hd,
    compositionRepresentableEtale _ _ haE (twoFiberProductFst_isRepresentableWith_gen f aS gX gS hSE),
    fun h => compositionRepresentableSurjective _ _ haE haS
      (twoFiberProductFst_isRepresentableWith_gen f aS gX gS h)⟩

set_option backward.isDefEq.respectTransparency false in
/-- In the cube of charts of a square which is étale over the 2-fibre product, the maps of schemes
between the charts commute, and the chart of the source corner is étale over the fibre product of
the charts of the two middle corners. -/
theorem chartCube_etale_lift {X S V U : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (v : StackInGroupoids.Hom V S) (ρX : StackInGroupoids.Hom U X)
    (ρV : StackInGroupoids.Hom U V)
    (σ : Iso (C := (U.toSchPseudofunctor ⟶ S.toSchPseudofunctor)) (ρX ≫ f) (ρV ≫ v))
    {S₀ V₀ X₀ U₀ : Scheme.{u}} (aS : StackInGroupoids.Hom (schemeStack S₀) S)
    (aV : StackInGroupoids.Hom (schemeStack V₀) V) (p : V₀ ⟶ S₀)
    (cellV : Iso (C := ((schemeStack V₀).toSchPseudofunctor ⟶ S.toSchPseudofunctor))
      (aV ≫ v) (schemeStackMap p ≫ aS))
    (gX : IsGroupoidValued X.toSchPseudofunctor)
    (gV : IsGroupoidValued (schemeStack V₀).toSchPseudofunctor)
    (hσ : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f v ρX ρV σ))
    (d : X₀ ⟶ S₀)
    (a₂ : StackInGroupoids.Hom (schemeStack X₀) (twoFibreProductStack f aS))
    (h₂E : IsRepresentableWith (HoldsViaSome @Etale) a₂)
    (hd : a₂ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f aS = schemeStackMap d)
    (a₃ : (schemeStack U₀).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (chartCubeMap f v ρX ρV σ aV ≫ chartCubeBase f v aS aV (schemeStackMap p) cellV) a₂)
    (h₃E : IsRepresentableWith (HoldsViaSome @Etale)
      (a₃ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} _ a₂))
    (k : U₀ ⟶ X₀) (hk : a₃ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} _ a₂ = schemeStackMap k)
    (m : U₀ ⟶ V₀) (hm : (a₃ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} _ a₂) ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ρV aV = schemeStackMap m) :
    ∃ comm : k ≫ d = m ≫ p, Etale (pullback.lift k m comm) := by
  obtain ⟨⟨esB⟩, ⟨γ⟩, ⟨eC⟩⟩ := nonempty_chartCube_isos f v ρX ρV σ aS aV
    (schemeStackMap p) cellV a₂ a₃ (schemeStackMap d) hd
    (schemeStackMap k) hk (schemeStackMap m) hm
  have comm : k ≫ d = m ≫ p := schemeStackMap_injective <|
    (schemeStackMap_comp_eq k d).trans
      ((hom_schemeStack_eq_of_iso eC).trans (schemeStackMap_comp_eq m p).symm)
  exact ⟨comm, etaleChartLift_of_twoCartesian (Y := twoFibreProductStack f aS)
    (Z := twoFibreProductStack (X := X) (Y := S) (Z := schemeStack V₀) f
        (CategoryStruct.comp (obj := SchPseudofunctor.{u})
          (X := (schemeStack V₀).toSchPseudofunctor)
          (Y := V.toSchPseudofunctor) (Z := S.toSchPseudofunctor) aV v))
    (chartCubeBase_isTwoCartesian f v aS aV (schemeStackMap p) cellV)
    d a₂ h₂E (eqToIso hd) _
    (compositionRepresentableEtale _ _ h₃E
      (chartCubeMap_isRepresentableEtale f v ρX ρV σ aV gX gV hσ))
    m esB k γ comm⟩

set_option backward.isDefEq.respectTransparency false in
/-- A 2-commutative square of Deligne–Mumford stacks whose source is étale over the 2-fibre product
has a compatible system of étale charts. -/
@[blueprint "etale_chart_cube_exists"]
theorem nonempty_etaleChartCube {X S V U : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (v : StackInGroupoids.Hom V S) (ρX : StackInGroupoids.Hom U X)
    (ρV : StackInGroupoids.Hom U V)
    (σ : Iso (C := (U.toSchPseudofunctor ⟶ S.toSchPseudofunctor)) (ρX ≫ f) (ρV ≫ v))
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hV : IsDeligneMumford V)
    (hU : IsDeligneMumford U)
    (hσ : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f v ρX ρV σ)) :
    Nonempty (EtaleChartCube f v ρX ρV σ) := by
  obtain ⟨S₀, aS, hSE, hSS⟩ := hS.exists_etale_atlas
  have dm := fun Z : Scheme.{u} => schemeStack_isDeligneMumford Z
  have gr := fun (Z : StackInGroupoids.{u}) (T : Scheme.{u}) => Z.isGroupoid T
  -- the charts of `V` and `X`
  obtain ⟨V₀, a₁, p, -, -, hp, hVE, hVS⟩ := exists_fibreProduct_chart v hV hS aS hSE
  obtain ⟨X₀, a₂, d, h₂E, h₂S, hd, hXE, -⟩ := exists_fibreProduct_chart f hX hS aS hSE
  obtain ⟨aV, haV⟩ : ∃ aV : (schemeStack V₀).toSchPseudofunctor ⟶ V.toSchPseudofunctor,
    a₁ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v aS = aV := ⟨_, rfl⟩
  obtain ⟨cellV⟩ : Nonempty (aV ≫ v ≅ schemeStackMap p ≫ aS) :=
    ⟨eqToIso (congrArg (· ≫ v) haV.symm) ≪≫ chartSquareIso v aS a₁ ≪≫
      Bicategory.whiskerRightIso (eqToIso hp) aS⟩
  replace hVE : IsRepresentableWith (HoldsViaSome @Etale) aV := haV ▸ hVE
  replace hVS : IsRepresentableWith (HoldsViaSome @Surjective) aV := haV ▸ hVS hSS
  obtain ⟨aX, haX⟩ : ∃ aX : (schemeStack X₀).toSchPseudofunctor ⟶ X.toSchPseudofunctor,
    a₂ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f aS = aX := ⟨_, rfl⟩
  let g : TauCeti.Stack.twoFiberProduct.{u + 1, u} ρV aV ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f aS :=
    chartCubeMap f v ρX ρV σ aV ≫ chartCubeBase f v aS aV (schemeStackMap p) cellV
  -- the chart of `U`
  obtain ⟨U₀, a₃, k, -, -, hk, h₃E, h₃S⟩ := exists_fibreProduct_chart
    (X := twoFibreProductStack ρV aV) (S := twoFibreProductStack f aS) g
    (dmStackFibreProduct_isDeligneMumford ρV aV hU hV (dm V₀))
    (dmStackFibreProduct_isDeligneMumford f aS hX hS (dm S₀)) a₂ h₂E
  obtain ⟨m, hm, -⟩ := schemeStackHom_representation
    ((a₃ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g a₂) ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ρV aV)
  obtain ⟨aU, haU⟩ : ∃ aU : (schemeStack U₀).toSchPseudofunctor ⟶ U.toSchPseudofunctor,
    (a₃ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g a₂) ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ρV aV = aU := ⟨_, rfl⟩
  -- the 2-cells
  obtain ⟨cellX, cellUX, cellUV, hcoh⟩ := exists_chartCube_cells f v ρX ρV σ aS aV
    (schemeStackMap p) cellV a₂ a₃ (schemeStack_hom_subsingleton S₀) (schemeStackMap d) hd
    (schemeStackMap k) hk (schemeStackMap m) hm aX haX aU haU
  obtain ⟨comm, hlift⟩ := chartCube_etale_lift f v ρX ρV σ aS aV p cellV
    (gr X) (gr _) hσ d a₂ h₂E hd a₃ h₃E k hk m hm
  have hUE := compositionRepresentableEtale _ _ h₃E
    (twoFiberProductFst_isRepresentableWith_gen ρV aV (gr U) (gr _) hVE)
  have hUS := compositionRepresentableSurjective _ _ h₃E (h₃S h₂S)
    (twoFiberProductFst_isRepresentableWith_gen ρV aV (gr U) (gr _) hVS)
  exact ⟨{
    S₀ := S₀, V₀ := V₀, X₀ := X₀, U₀ := U₀
    aS := aS, aV := aV, aX := aX, aU := aU
    etale_aS := hSE
    etale_aV := hVE
    etale_aX := haX ▸ hXE
    etale_aU := haU ▸ hUE
    surjective_aU := haU ▸ hUS
    d := d, p := p, k := k, m := m, comm := comm, etale_lift := hlift
    cellX := cellX, cellV := cellV, cellUX := cellUX, cellUV := cellUV
    coherence := hcoh }⟩

end HodgeAtoms.Stack
