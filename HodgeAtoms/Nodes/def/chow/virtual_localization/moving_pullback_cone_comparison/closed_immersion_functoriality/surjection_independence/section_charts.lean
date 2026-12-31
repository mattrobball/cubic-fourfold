module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.bundle_pullback_map_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.rank_locus_conormal_compare
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.cell_component
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.cone_matrix
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.embedding_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.section_iso
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_bundle_equiv_helpers

/-!
# Sections of a bundle given by maps to its total space, on charts
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A map to the total space of a bundle over `ζ` is given by a section of the pullback of the bundle along
`ζ`, and by only one. -/
theorem exists_section_of_cell {W C : StackInGroupoids.{u}} (hW : IsDeligneMumford W) {r : ℕ}
    {N : StackFiniteLocallyFreeModule W} (V : AlgebraicVectorBundleTotalSpaceZeroSection W hW r N)
    (e : StackInGroupoids.Hom C V.total) (ζ : StackInGroupoids.Hom C W)
    (χ : @Iso (C.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (e.vcomp V.proj) ζ) :
    ∃ σ : ((map ζ).op ⋙ N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).sections,
      (∀ y : C.toSchPseudofunctor.CoGrothendieck, V.universal.1 (op ((map e).obj y)) =
        (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          ((coGrothendieckMapIso χ).hom.app y).op (σ.1 (op y))) ∧
      ∀ (y : C.toSchPseudofunctor.CoGrothendieck)
        (t : (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op ((map ζ).obj y))),
        V.universal.1 (op ((map e).obj y)) =
          (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
            ((coGrothendieckMapIso χ).hom.app y).op t → σ.1 (op y) = t := by
  let F := N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  have hF : ∀ {a b c : W.toSchPseudofunctor.CoGrothendieck} (f : a ⟶ b) (f' : b ⟶ c) (t : F.obj (op c)),
      F.map f.op (F.map f'.op t) = F.map (f ≫ f').op t := by
    intro a b c f f' t
    rw [op_comp, Functor.map_comp]
    rfl
  have hF₁ : ∀ {a : W.toSchPseudofunctor.CoGrothendieck} (f : a ⟶ a) (_ : f = 𝟙 a) (t : F.obj (op a)),
      F.map f.op t = t := by
    intro a f h t
    subst h
    rw [op_id, F.map_id]
    rfl
  let i := coGrothendieckMapIso χ
  let v : ∀ y : C.toSchPseudofunctor.CoGrothendieck, F.obj (op ((map V.proj).obj ((map e).obj y))) :=
    fun y => V.universal.1 (op ((map e).obj y))
  have hv : ∀ {y y' : C.toSchPseudofunctor.CoGrothendieck} (g : y ⟶ y'),
      F.map ((map (e.vcomp V.proj)).map g).op (v y') = v y := by
    intro y y' g
    have h : F.map ((map V.proj).map ((map e).map g)).op (v y') = v y := V.universal.2 ((map e).map g).op
    exact (congrArg (fun k : (map V.proj).obj ((map e).obj y) ⟶ (map V.proj).obj ((map e).obj y') =>
      F.map k.op (v y')) (map_vcomp_map e V.proj g)).trans h
  refine ⟨⟨fun y => F.map (i.inv.app y.unop).op (v y.unop), fun {y y'} g => ?_⟩, fun y => ?_, fun y t h => ?_⟩
  · refine (hF ((map ζ).map g.unop) (i.inv.app y.unop) (v y.unop)).trans ?_
    refine (congrArg (fun k => F.map k.op (v y.unop)) (i.inv.naturality g.unop)).trans ?_
    exact (hF _ _ _).symm.trans (congrArg _ (hv g.unop))
  · exact ((hF _ _ _).trans (hF₁ _ (i.hom_inv_id_app y) _)).symm
  · refine (congrArg (F.map (i.inv.app y).op) h).trans ?_
    exact (hF _ _ _).trans (hF₁ _ (i.inv_hom_id_app y) _)

/-- A chart for the section of a map `e` at a test point `y` gives one for the composite of `e` with a map `c`,
at a test point `y'` whose image under `c` has an arrow to `y`. -/
theorem universal_eq_of_comp {W C C' : StackInGroupoids.{u}} (hW : IsDeligneMumford W) {r : ℕ}
    {N : StackFiniteLocallyFreeModule W} (V : AlgebraicVectorBundleTotalSpaceZeroSection W hW r N)
    (e : StackInGroupoids.Hom C V.total) (ζ : StackInGroupoids.Hom C W)
    (χ : @Iso (C.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (e.vcomp V.proj) ζ)
    (c : StackInGroupoids.Hom C' C) (ζ' : StackInGroupoids.Hom C' W)
    (κ : @Iso (C'.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (c.vcomp ζ) ζ') :
    ∃ χ' : @Iso (C'.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory ((c.vcomp e).vcomp V.proj) ζ',
      ∀ (y' : C'.toSchPseudofunctor.CoGrothendieck) (y : C.toSchPseudofunctor.CoGrothendieck)
        (g : (map c).obj y' ⟶ y) (v : W.toSchPseudofunctor.CoGrothendieck)
        (n : (map ζ).obj y ⟶ v) (n' : (map ζ').obj y' ⟶ v)
        (_ : (coGrothendieckMapIso κ).hom.app y' ≫ n' = (map ζ).map g ≫ n)
        (φ : Over.mk n.base ⟶ (MorphismProperty.Over.forget _ _ v.base).obj
          ((totalSpaceScheme v.base).obj (N.pullback v)))
        (φ' : Over.mk n'.base ⟶ (MorphismProperty.Over.forget _ _ v.base).obj
          ((totalSpaceScheme v.base).obj (N.pullback v)))
        (_ : φ'.left = (show y'.base ⟶ y.base from g.base) ≫ φ.left)
        (_ : V.universal.1 (op ((map e).obj y)) =
          (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
            ((coGrothendieckMapIso χ).hom.app y).op (bundleChartSection N n φ)),
        V.universal.1 (op ((map (c.vcomp e)).obj y')) =
          (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
            ((coGrothendieckMapIso χ').hom.app y').op (bundleChartSection N n' φ') := by
  let F := N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  have hF : ∀ {a b c : W.toSchPseudofunctor.CoGrothendieck} (f : a ⟶ b) (f' : b ⟶ c) (t : F.obj (op c)),
      F.map f.op (F.map f'.op t) = F.map (f ≫ f').op t := by
    intro a b c f f' t
    rw [op_comp, Functor.map_comp]
    rfl
  obtain ⟨χ₁, hχ₁⟩ := exists_whisker_section_cell c e V.proj ζ χ
  refine ⟨χ₁ ≪≫ κ, fun y' y g v n n' hn φ φ' hφ h => ?_⟩
  have h₁ := universal_eq_of_arrow hW V e ζ χ g n φ h
  have hK : ((coGrothendieckMapIso κ).hom.app y').base = 𝟙 _ :=
    (congrArg (fun k => k.base) (coGrothendieckMapIso_hom_app κ y')).trans
      (Pseudofunctor.CoGrothendieck.ι_map_base _ _ _)
  refine Eq.trans h₁ ?_
  have h₂ : (coGrothendieckMapIso (χ₁ ≪≫ κ)).hom.app y' =
      (coGrothendieckMapIso χ).hom.app ((map c).obj y') ≫ (coGrothendieckMapIso κ).hom.app y' :=
    (coGrothendieckMapIso_trans_app χ₁ κ y').trans (congrArg (· ≫ _) (hχ₁ y'))
  refine Eq.trans ?_ (congrArg (fun k => F.map k.op (bundleChartSection N n' φ')) h₂).symm
  refine Eq.trans ?_ (hF ((coGrothendieckMapIso χ).hom.app ((map c).obj y'))
    ((coGrothendieckMapIso κ).hom.app y') _)
  refine congrArg (F.map ((coGrothendieckMapIso χ).hom.app ((map c).obj y')).op) ?_
  refine Eq.trans ?_ (map_bundleChartSection N ((coGrothendieckMapIso κ).hom.app y') n' φ').symm
  refine bundleChartSection_congr N hn.symm _ _ ?_
  exact hφ.symm.trans ((Category.id_comp _).symm.trans (congrArg (· ≫ φ'.left) hK.symm))

/-- A chart map gives the same section of a bundle and of its pullback along the identity. -/
theorem bundleChartSection_unit_pullback {W : StackInGroupoids.{u}} (N : StackFiniteLocallyFreeModule W)
    {x v : W.toSchPseudofunctor.CoGrothendieck} (n : x ⟶ v)
    (φ : Over.mk n.base ⟶ (MorphismProperty.Over.forget _ _ v.base).obj
      ((totalSpaceScheme v.base).obj (N.pullback v))) :
    bundleChartSection (stackFiniteLocallyFree_pullback (𝟙 W.toSchPseudofunctor) N) n φ =
      bundleChartSection N n φ :=
  (bundleChartSection_pullback_eq (𝟙 W.toSchPseudofunctor) N n φ).trans
    (bundleChartSection_congr N (Pseudofunctor.CoGrothendieck.map_id_map n) _ _ rfl)

/-- Restriction of sections of the pullback of a bundle along the identity is restriction of sections of the
bundle. -/
theorem unit_pullback_map {W : StackInGroupoids.{u}} (N : StackFiniteLocallyFreeModule W)
    {x v : W.toSchPseudofunctor.CoGrothendieck} (n : x ⟶ v)
    (t : (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op v)) :
    ((stackFiniteLocallyFree_pullback (𝟙 W.toSchPseudofunctor) N).carrier.val.presheaf ⋙
        CategoryTheory.forget AddCommGrpCat).map n.op t =
      (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map n.op t :=
  congrArg (fun k : x ⟶ v => (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map k.op t)
    (Pseudofunctor.CoGrothendieck.map_id_map n)

/-- The total space of the pullback of a bundle along the identity maps to the total space of the bundle by
an equivalence which preserves the universal section. -/
theorem exists_unit_pullback_equiv {S : Scheme.{u}} {W : StackOver S} (hW : IsDeligneMumford W.X) {r : ℕ}
    {N : StackFiniteLocallyFreeModule W.X} (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW r N)
    (V' : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW r
      (stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N)) :
    ∃ (u : StackOver.Hom (bundleTotalSpace hW V') (bundleTotalSpace hW V))
      (_ : u.left.vcomp V.proj = V'.proj.vcomp (𝟙 W.X.toSchPseudofunctor)),
      u.left.IsFiberwiseEquiv ∧
      IsTwoCartesian u.left (bundleProj hW V').left (bundleProj hW V).left (𝟙 W.X.toSchPseudofunctor) ∧
      ∀ y : V'.total.toSchPseudofunctor.CoGrothendieck,
        ∃ k : (map V.proj).obj ((map u.left).obj y) = (map V'.proj).obj y,
          V.universal.1 (op ((map u.left).obj y)) =
            (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom k).op
              (V'.universal.1 (op y)) := by
  obtain ⟨u₀, hproj, hcart, hsec⟩ := exists_bundleTotal_map_universal_withCell hW hW N
    (stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N) V V'
    (𝟙 W.X.toSchPseudofunctor) (pullbackPresheafIso (𝟙 W.X.toSchPseudofunctor) N)
  have hbase : u₀.vcomp (bundleTotalSpace hW V).toBase = (bundleTotalSpace hW V').toBase := by
    have h1 : (u₀.vcomp V.proj).vcomp W.toBase =
        (V'.proj.vcomp (𝟙 W.X.toSchPseudofunctor)).vcomp W.toBase :=
      congrArg (fun k => k.vcomp W.toBase) hproj
    exact (congrArg (fun k => u₀.vcomp k) (Over.w (bundleProj hW V)).symm).trans
      ((vcomp_assoc_schemeStack u₀ V.proj W.toBase).trans (h1.trans
        ((vcomp_assoc_schemeStack V'.proj (𝟙 W.X.toSchPseudofunctor) W.toBase).symm.trans
          ((congrArg (fun k => V'.proj.vcomp k) (Over.w (𝟙 (StackOver.toOver W)))).trans
            (Over.w (bundleProj hW V'))))))
  let u : StackOver.Hom (bundleTotalSpace hW V') (bundleTotalSpace hW V) := Over.homMk u₀ hbase
  have hc : IsTwoCartesian u.left (bundleProj hW V').left (bundleProj hW V).left
      (𝟙 W.X.toSchPseudofunctor) := isTwoCartesian_of_withCell hcart
  refine ⟨u, hproj, isFiberwiseEquiv_of_isTwoCartesian_bottom hc
    (StackInGroupoids.Hom.isFiberwiseEquiv_id W.X), hc, fun y => ?_⟩
  obtain ⟨k, hk⟩ := hsec y
  exact ⟨k, hk.trans (congrArg _ (pullbackPresheafIso_hom_app (𝟙 W.X.toSchPseudofunctor) N _ _))⟩

/-- **Maps to the total space of the pullback of a bundle along the identity.** The section of such a map is
also the section of its composite with the equivalence to the total space of the bundle. -/
theorem universal_eq_of_unit_pullback {W : StackInGroupoids.{u}} (hW : IsDeligneMumford W) {r : ℕ}
    {N : StackFiniteLocallyFreeModule W} (V : AlgebraicVectorBundleTotalSpaceZeroSection W hW r N)
    (V' : AlgebraicVectorBundleTotalSpaceZeroSection W hW r
      (stackFiniteLocallyFree_pullback (𝟙 W.toSchPseudofunctor) N))
    (u : StackInGroupoids.Hom V'.total V.total)
    (hproj : u.vcomp V.proj = V'.proj.vcomp (𝟙 W.toSchPseudofunctor))
    (hsec : ∀ y : V'.total.toSchPseudofunctor.CoGrothendieck,
      ∃ k : (map V.proj).obj ((map u).obj y) = (map V'.proj).obj y,
        V.universal.1 (op ((map u).obj y)) =
          (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom k).op
            (V'.universal.1 (op y)))
    {C : StackInGroupoids.{u}} (e : StackInGroupoids.Hom C V'.total) (ζ : StackInGroupoids.Hom C W)
    (χ : @Iso (C.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (e.vcomp V'.proj) ζ) :
    ∃ χ' : @Iso (C.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory ((e.vcomp u).vcomp V.proj) ζ,
      ∀ (y : C.toSchPseudofunctor.CoGrothendieck)
        (t : (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op ((map ζ).obj y)))
        (_ : V'.universal.1 (op ((map e).obj y)) =
          (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
            ((coGrothendieckMapIso χ).hom.app y).op t),
        V.universal.1 (op ((map (e.vcomp u)).obj y)) =
          (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
            ((coGrothendieckMapIso χ').hom.app y).op t := by
  let F := N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  have hF : ∀ {a b c : W.toSchPseudofunctor.CoGrothendieck} (f : a ⟶ b) (f' : b ⟶ c) (t : F.obj (op c)),
      F.map f.op (F.map f'.op t) = F.map (f ≫ f').op t := by
    intro a b c f f' t
    rw [op_comp, Functor.map_comp]
    rfl
  obtain ⟨υ, hυ⟩ := exists_cell_comp_id (f := u.vcomp V.proj) (g := V'.proj)
    (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hproj)
  obtain ⟨χ₁, hχ₁⟩ := exists_whisker_section_cell e u V.proj V'.proj υ
  refine ⟨χ₁ ≪≫ χ, fun y t h => ?_⟩
  obtain ⟨k, hk⟩ := hsec ((map e).obj y)
  have h₁ : (coGrothendieckMapIso χ₁).hom.app y = eqToHom k :=
    (hχ₁ y).trans ((hυ _).trans (coGrothendieckMapIso_eqToIso_app hproj _))
  have h₂ : (coGrothendieckMapIso (χ₁ ≪≫ χ)).hom.app y =
      eqToHom k ≫ (coGrothendieckMapIso χ).hom.app y :=
    (coGrothendieckMapIso_trans_app χ₁ χ y).trans (congrArg (· ≫ (coGrothendieckMapIso χ).hom.app y) h₁)
  refine Eq.trans ?_ (congrArg (fun k => F.map k.op t) h₂).symm
  refine Eq.trans ?_ (hF (eqToHom k) ((coGrothendieckMapIso χ).hom.app y) t)
  exact hk.trans (congrArg (F.map (eqToHom k).op) h)

/-- The matrix comparing two maps of a normal cone to a trivialized bundle, for maps with a given structure
morphism. -/
theorem exists_matrix_of_left_eq {U T : Scheme.{u}} [IsAffine U] (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i] (E : FiniteLocallyFreeSheaf U) {I : Type u} [Fintype I]
    (e : E ≅ FiniteLocallyFreeSheaf.free U I) (q₀ q₁ : E.dual.obj ⟶ i.conormal.obj) [Epi q₀]
    {k : (Over.mk i.normalConeToBase).left ⟶ U} (hk : k = i.normalConeToBase)
    (φ₀ φ₁ : Over.mk k ⟶ (MorphismProperty.Over.forget _ _ U).obj ((totalSpaceScheme U).obj E))
    (h₀ : φ₀.left = (normalConeToTotalSpace i E q₀).left)
    (h₁ : φ₁.left = (normalConeToTotalSpace i E q₁).left) :
    ∃ A : Matrix I I Γ(U, ⊤),
      totalSpaceFreeHomEquiv I (Over.mk k) (φ₁ ≫ (MorphismProperty.Over.forget _ _ U).map
          ((totalSpaceScheme U).map e.hom)) =
        (A.map (Scheme.Hom.appTop k)).mulVec (totalSpaceFreeHomEquiv I (Over.mk k)
          (φ₀ ≫ (MorphismProperty.Over.forget _ _ U).map ((totalSpaceScheme U).map e.hom))) := by
  subst hk
  obtain rfl : φ₀ = normalConeToTotalSpace i E q₀ := Over.OverMorphism.ext h₀
  obtain rfl : φ₁ = normalConeToTotalSpace i E q₁ := Over.OverMorphism.ext h₁
  exact exists_matrix_normalConeToTotalSpace i E e q₀ q₁

end HodgeAtoms.Stack
