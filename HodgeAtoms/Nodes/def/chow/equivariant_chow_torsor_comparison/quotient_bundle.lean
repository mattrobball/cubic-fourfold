module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_vector_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
public import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
public import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_linearized
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_torsor
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_descent
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_precomp_equiv

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {K : Type u} [Field K] {t : ℕ}

local notation "S" => Spec (CommRingCat.of K)
local notation "T" => TauCeti.SplitTorus.groupScheme K (ULift (Fin t))
local notation "BT" => quotientStackOver (Grp.X T) (Over.mk (𝟙 S))

/-- Precomposing the two top arrows of a 2-Cartesian square with a fibrewise equivalence
keeps the square 2-Cartesian. -/
private theorem isTwoCartesian_precomp_equiv {A' A B C D : StackInGroupoids.{u}}
    {e : StackInGroupoids.Hom A' A} (he : e.IsFiberwiseEquiv)
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (h : IsTwoCartesian top left right bottom) :
    IsTwoCartesian (e.vcomp top) (e.vcomp left) right bottom := by
  classical
  let idC : StackInGroupoids.Hom C C := Pseudofunctor.StrongTrans.id C.toSchPseudofunctor
  have hid : idC.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro Tm
    exact Functor.IsEquivalence.mk' (𝟭 _) (Iso.refl _) (Iso.refl _)
  have hapex : IsTwoCartesian e (e.vcomp left) left idC := by
    refine isTwoCartesian_of_isFiberwiseEquiv he hid
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (e.vcomp left)).inv.as ?_
    intro U
    rw [← Pseudofunctor.StrongTrans.isoApp_inv]
    infer_instance
  have hpaste : IsTwoCartesian (e.vcomp top) (e.vcomp left) right (idC.vcomp bottom) :=
    isTwoCartesian_paste_left h hapex rfl rfl
  exact isTwoCartesian_of_iso_bottom
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) bottom) hpaste

/-- The quotient map of an equivariant map whose underlying map is a representable open
immersion is a representable open immersion. -/
private theorem quotientMap_representableOpenImmersion {SS : Scheme.{u}} (G : Grp (Over SS))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack SS)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action)
    (hj : representableOpenImmersion
      (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor
      (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor
      (coherentActionUnderlyingMap G X A Y D f).left) :
    representableOpenImmersion (stackActionQuotient G Y D).X.toSchPseudofunctor
      (stackActionQuotient G X A).X.toSchPseudofunctor
      (stackActionQuotientMap G X Y A D f).left := by
  obtain ⟨k, t, sq, hlift⟩ := stackActionQuotientMap_unit_isTwoCartesian G X Y A D f
  exact representableOpenImmersion_of_isTwoCartesian_of_locallyLiftable sq hlift hj

/-- Composing an action quotient map with the forgetful map to `BG` is the forgetful map
on the source. -/
private theorem quotientMap_forget_iso {SS : Scheme.{u}} (G : Grp (Over SS))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack SS)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (stackActionQuotient G X A).X.toSchPseudofunctor)
        (G := (quotientStackOver G.X (Over.mk (𝟙 SS))).X.toSchPseudofunctor))
      ((stackActionQuotientMap G X Y A D f).left.vcomp
        (stackActionQuotientForget G Y D).left)
      (stackActionQuotientForget G X A).left) := by
  classical
  let presX := stackActionQuotientSlicePresentation G X A
  let presY := stackActionQuotientSlicePresentation G Y D
  have hP := stackActionQuotient_isStack G X A presX.1 presX.2.val presX.2.property
  have hQ := stackActionQuotient_isStack G Y D presY.1 presY.2.val presY.2.property
  have groupoid : ∀ U : (Over SS)ᵒᵖ, IsGroupoid ((quotientSlice G.X (Over.mk (𝟙 SS))).obj ⟨U⟩) :=
    fun U => by
      change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 SS)) U.unop)
      infer_instance
  exact ⟨StackOver.ofSliceMapComp hP.1 hQ.1 groupoid hP.2 hQ.2
    (quotientSlice_isStack G.X (Over.mk (𝟙 SS)))
    (stackActionQuotientSliceMap G X Y A D f) (stackActionQuotientSliceForget G Y D)
    (stackActionQuotientSliceForget G X A)
    (stackActionQuotientSliceForgetComparison G X Y A D f)
    (stackActionQuotientSliceForgetComparison_base G X Y A D f)⟩

/-- The quotient stacks of the representation space `V` and its invariant open `U` for a
split-torus good pair: the projection `[V/T] → [Pt/T]` is a vector bundle projection of rank
`a.pair.dimension`, the map `[U/T] → [V/T]` is a representable open immersion, and after
replacing `[U/T]` by the scheme quotient the composite to `BT` is the classifying map. -/
@[blueprint "HodgeAtoms.Stack.torusQuotientBundle_exists"]
theorem torusQuotientBundle_exists {v d : ℤ}
    (a : EdidinGrahamStablePair (K := K) t v d) :
    letI := a.pair.action
    ∃ (Q V : StackOver S) (p : StackOver.Hom V Q)
      (j : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))) V)
      (ft : StackOver.Hom Q BT) (inv : StackOver.Hom BT Q)
      (kV : StackInGroupoids.Hom
        (schemeStack (AffineSpace (ULift.{u} (Fin a.pair.dimension)) S)) V.X)
      (t0 : StackInGroupoids.Hom (schemeStack S) (BT).X),
      IsStackVectorBundleProjection p.left a.pair.dimension ∧
      representableOpenImmersion V.X.toSchPseudofunctor
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))).X.toSchPseudofunctor
        j.left ∧
      ft.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (BT).X.toSchPseudofunctor) (G := (BT).X.toSchPseudofunctor))
        (inv.left.vcomp ft.left) (Pseudofunctor.StrongTrans.id (BT).X.toSchPseudofunctor)) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := Q.X.toSchPseudofunctor) (G := Q.X.toSchPseudofunctor))
        (ft.left.vcomp inv.left) (Pseudofunctor.StrongTrans.id Q.X.toSchPseudofunctor)) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackOver.ofAlgSpace
            (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))).X.toSchPseudofunctor)
          (G := (BT).X.toSchPseudofunctor))
        ((j.left.vcomp p.left).vcomp ft.left) a.classifying.left) ∧
      IsTwoCartesian kV (HodgeAtoms.schemeStackMap
        ((AffineSpace (ULift.{u} (Fin a.pair.dimension)) S) ↘ S))
        (p.left.vcomp ft.left) t0 ∧
      (∀ (Tm : Scheme.{u}) (x : Tm ⟶ S),
        ∃ e : (HodgeAtoms.Stack.sliceExtensionTotalComparison
            (quotientSlice (Grp.X T) (Over.mk (𝟙 S)))).obj
              ⟨Tm, (t0.app ⟨op Tm⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅
            (trivialTorsorFunctor T).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice (Grp.X T)
            (Over.mk (𝟙 S)))).map e.hom = eqToHom h) ∧
      (∀ (Tm : Scheme.{u}) (u : Tm ⟶ a.pair.openTorsor.E.left),
        ∃ w : (StackOver.ofAlgSpace (Over.mk
            (AlgSpace.ofScheme.map a.pair.quotient.hom))).X.toSchPseudofunctor.obj ⟨op Tm⟩,
          Nonempty ((j.left.app ⟨op Tm⟩).toFunctor.obj w ≅
            (kV.app ⟨op Tm⟩).toFunctor.obj ⟨⟨u ≫ a.pair.openTorsor.eps.left⟩⟩)) := by
  classical
  have hAff : IsAffineHom (Grp.X T).hom := splitTorus_isAffineHom t
  have hFlat : Flat (Grp.X T).hom := splitTorus_flat t
  have hLfp : LocallyOfFinitePresentation (Grp.X T).hom :=
    splitTorus_locallyOfFinitePresentation t
  letI := hAff
  letI := hFlat
  letI := hLfp
  let Vb : Over S := Over.mk ((AffineSpace (ULift.{u} (Fin a.pair.dimension)) S) ↘ S)
  letI : ModObj (Grp.X T) Vb := a.pair.action
  let Ub : Over S := a.pair.openTorsor.E
  letI : ModObj (Grp.X T) Ub := a.pair.openTorsor.act
  let Pt : Over S := Over.mk (𝟙 S)
  letI : ModObj (Grp.X T) Pt := ModObj.trivialAction (Grp.X T) Pt
  have : IsModHom (Grp.X T) a.pair.openTorsor.eps := a.pair.openTorsor.isEquivariant
  have : IsOpenImmersion a.pair.openTorsor.eps.left := a.pair.isOpen
  let toPt : Vb ⟶ Pt :=
    Over.homMk ((AffineSpace (ULift.{u} (Fin a.pair.dimension)) S) ↘ S) (Category.comp_id _)
  have : IsModHom (Grp.X T) toPt := toPoint_isModHom T Vb
  obtain ⟨X_V, A_V, hXV, hAV, -⟩ := stackActionQuotient_ofScheme T Vb
  obtain ⟨X_U, A_U, hXU, hAU, -⟩ := stackActionQuotient_ofScheme T Ub
  obtain ⟨X_Pt, A_Pt, hXPt, hAPt, -⟩ := stackActionQuotient_ofScheme T Pt
  let f_p : A_V.action ⟶ A_Pt.action :=
    eqToHom hAV ≫ schemeActionMapStrongTrans T toPt ≫ eqToHom hAPt.symm
  let f_j : A_U.action ⟶ A_V.action :=
    eqToHom hAU ≫ schemeActionMapStrongTrans T a.pair.openTorsor.eps ≫ eqToHom hAV.symm
  have hlin : IsCoherentActionLinearizedVectorBundle T f_p a.pair.dimension :=
    linearAction_isCoherentActionLinearizedVectorBundle T a.pair.dimension
      a.pair.action a.pair.linear A_V A_Pt hAV hAPt f_p rfl
  have hpBT : IsStackVectorBundleProjection
      (stackActionQuotientMap T X_V X_Pt A_V A_Pt f_p).left a.pair.dimension :=
    stackActionQuotientMap_isStackVectorBundleProjection T X_V X_Pt A_V A_Pt f_p
      a.pair.dimension hlin
  have hj_under : representableOpenImmersion
      (StackOver.ofSlice X_V.val X_V.property.1 X_V.property.2).X.toSchPseudofunctor
      (StackOver.ofSlice X_U.val X_U.property.1 X_U.property.2).X.toSchPseudofunctor
      (coherentActionUnderlyingMap T X_U A_U X_V A_V f_j).left :=
    coherentActionUnderlyingMap_openImmersion T a.pair.openTorsor.eps X_U X_V A_U A_V
      hXU hXV hAU hAV f_j rfl
  have hj_quot : representableOpenImmersion
      (stackActionQuotient T X_V A_V).X.toSchPseudofunctor
      (stackActionQuotient T X_U A_U).X.toSchPseudofunctor
      (stackActionQuotientMap T X_U X_V A_U A_V f_j).left :=
    quotientMap_representableOpenImmersion T X_U X_V A_U A_V f_j hj_under
  obtain ⟨eU, heU, ⟨hcellU⟩⟩ :=
    quotientStack_openTorsor_equiv T a.pair.quotient a.pair.torsorObject X_U A_U hAU
      a.classifying a.classifies
  have hft : (stackActionQuotientForget T X_Pt A_Pt).left.IsFiberwiseEquiv :=
    stackActionQuotientForget_point_isFiberwiseEquiv T X_Pt A_Pt hAPt
  obtain ⟨inv, -, ⟨c1⟩, ⟨c2⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv
    (stackActionQuotientForget T X_Pt A_Pt) hft
  let j : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom)))
      (stackActionQuotient T X_V A_V) :=
    @CategoryStruct.comp (Over (schemeStack S)) _
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))).toOver
      (stackActionQuotient T X_U A_U).toOver (stackActionQuotient T X_V A_V).toOver
      eU (stackActionQuotientMap T X_U X_V A_U A_V f_j)
  have hj : representableOpenImmersion
      (stackActionQuotient T X_V A_V).X.toSchPseudofunctor
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))).X.toSchPseudofunctor
      j.left := by
    change representableOpenImmersion
      (stackActionQuotient T X_V A_V).X.toSchPseudofunctor
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))).X.toSchPseudofunctor
      (eU.left.vcomp (stackActionQuotientMap T X_U X_V A_U A_V f_j).left)
    exact representableOpenImmersion_vcomp_of_isFiberwiseEquiv eU.left heU _ hj_quot
  obtain ⟨i1⟩ := quotientMap_forget_iso T X_U X_V A_U A_V f_j
  obtain ⟨i2⟩ := quotientMap_forget_iso T X_V X_Pt A_V A_Pt f_p
  have hcell : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.ofAlgSpace
          (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))).X.toSchPseudofunctor)
        (G := (BT).X.toSchPseudofunctor))
      ((j.left.vcomp (stackActionQuotientMap T X_V X_Pt A_V A_Pt f_p).left).vcomp
        (stackActionQuotientForget T X_Pt A_Pt).left)
      a.classifying.left) := by
    have hα1 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackOver.ofAlgSpace
            (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))).X.toSchPseudofunctor)
          (G := (BT).X.toSchPseudofunctor))
        (((eU.left ≫ (stackActionQuotientMap T X_U X_V A_U A_V f_j).left) ≫
            (stackActionQuotientMap T X_V X_Pt A_V A_Pt f_p).left) ≫
          (stackActionQuotientForget T X_Pt A_Pt).left)
        ((eU.left ≫ (stackActionQuotientMap T X_U X_V A_U A_V f_j).left) ≫
          ((stackActionQuotientMap T X_V X_Pt A_V A_Pt f_p).left ≫
            (stackActionQuotientForget T X_Pt A_Pt).left)) :=
      α_ _ _ _
    have hw2 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackOver.ofAlgSpace
            (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))).X.toSchPseudofunctor)
          (G := (BT).X.toSchPseudofunctor))
        ((eU.left ≫ (stackActionQuotientMap T X_U X_V A_U A_V f_j).left) ≫
          ((stackActionQuotientMap T X_V X_Pt A_V A_Pt f_p).left ≫
            (stackActionQuotientForget T X_Pt A_Pt).left))
        ((eU.left ≫ (stackActionQuotientMap T X_U X_V A_U A_V f_j).left) ≫
          (stackActionQuotientForget T X_V A_V).left) :=
      Bicategory.whiskerLeftIso _ i2
    have hα2 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackOver.ofAlgSpace
            (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))).X.toSchPseudofunctor)
          (G := (BT).X.toSchPseudofunctor))
        ((eU.left ≫ (stackActionQuotientMap T X_U X_V A_U A_V f_j).left) ≫
          (stackActionQuotientForget T X_V A_V).left)
        (eU.left ≫ ((stackActionQuotientMap T X_U X_V A_U A_V f_j).left ≫
          (stackActionQuotientForget T X_V A_V).left)) :=
      α_ _ _ _
    have hw1 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackOver.ofAlgSpace
            (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))).X.toSchPseudofunctor)
          (G := (BT).X.toSchPseudofunctor))
        (eU.left ≫ ((stackActionQuotientMap T X_U X_V A_U A_V f_j).left ≫
          (stackActionQuotientForget T X_V A_V).left))
        (eU.left ≫ (stackActionQuotientForget T X_U A_U).left) :=
      Bicategory.whiskerLeftIso _ i1
    exact ⟨hα1 ≪≫ hw2 ≪≫ hα2 ≪≫ hw1 ≪≫ hcellU⟩
  -- The unit-square data over `V` and `BT`, with the open-lift property.
  obtain ⟨k_U, t_V, kY_V, t0, hsq_j, hsq_unit, ht0, hiso_V, -⟩ :=
    stackActionQuotientMap_unit_isTwoCartesian_forget T X_U X_V A_U A_V f_j
  have hFV_grp : ∀ W : (Over S)ᵒᵖ,
      IsGroupoid ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Vb)).obj ⟨W⟩) :=
    fun W => hXV ▸ X_V.property.1 W
  have hFV_stack : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Vb)).IsStack
      (Scheme.fppfTopology.over S) :=
    hXV ▸ X_V.property.2
  have hFU_grp : ∀ W : (Over S)ᵒᵖ,
      IsGroupoid ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Ub)).obj ⟨W⟩) :=
    fun W => hXU ▸ X_U.property.1 W
  have hFU_stack : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Ub)).IsStack
      (Scheme.fppfTopology.over S) :=
    hXU ▸ X_U.property.2
  let eV_raw := ofAlgSpace_to_ofSlice Vb hFV_grp hFV_stack
  let eU_raw := ofAlgSpace_to_ofSlice Ub hFU_grp hFU_stack
  have hX_V_eq := ofSlice_eq_of_eq hXV.symm hFV_grp hFV_stack
    X_V.property.1 X_V.property.2
  have hX_U_eq := ofSlice_eq_of_eq hXU.symm hFU_grp hFU_stack
    X_U.property.1 X_U.property.2
  let eV_sch : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Vb.hom)))
      (StackOver.ofSlice X_V.val X_V.property.1 X_V.property.2) :=
    hX_V_eq ▸ eV_raw
  let eU_sch : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Ub.hom)))
      (StackOver.ofSlice X_U.val X_U.property.1 X_U.property.2) :=
    hX_U_eq ▸ eU_raw
  have hfib_cast : ∀ {A B₁ B₂ : StackOver S} (h : B₁ = B₂) (e : StackOver.Hom A B₁),
      e.left.IsFiberwiseEquiv → (h ▸ e : StackOver.Hom A B₂).left.IsFiberwiseEquiv := by
    rintro A B₁ _ rfl e he; exact he
  have heV_sch : eV_sch.left.IsFiberwiseEquiv :=
    hfib_cast hX_V_eq eV_raw (ofAlgSpace_to_ofSlice_isFiberwiseEquiv Vb hFV_grp hFV_stack)
  have heU_sch : eU_sch.left.IsFiberwiseEquiv :=
    hfib_cast hX_U_eq eU_raw (ofAlgSpace_to_ofSlice_isFiberwiseEquiv Ub hFU_grp hFU_stack)
  let V' : StackOver S := stackActionQuotient T X_V A_V
  let kV : StackInGroupoids.Hom
      (schemeStack (AffineSpace (ULift.{u} (Fin a.pair.dimension)) S)) V'.X :=
    eV_sch.left.vcomp kY_V
  have hbaseV : eV_sch.left.vcomp
      (StackOver.ofSlice X_V.val X_V.property.1 X_V.property.2).toBase =
      HodgeAtoms.schemeStackMap Vb.hom := Over.w eV_sch
  have hsq_V0 : IsTwoCartesian (eV_sch.left.vcomp kY_V)
      (eV_sch.left.vcomp
        (StackOver.ofSlice X_V.val X_V.property.1 X_V.property.2).toBase)
      (stackActionQuotientForget T X_V A_V).left t0 :=
    isTwoCartesian_precomp_equiv heV_sch hsq_unit
  have hsq_V : IsTwoCartesian kV
      (HodgeAtoms.schemeStackMap
        ((AffineSpace (ULift.{u} (Fin a.pair.dimension)) S) ↘ S))
      ((stackActionQuotientMap T X_V X_Pt A_V A_Pt f_p).left.vcomp
        (stackActionQuotientForget T X_Pt A_Pt).left) t0 := by
    have h1 : IsTwoCartesian (eV_sch.left.vcomp kY_V)
        (HodgeAtoms.schemeStackMap Vb.hom)
        (stackActionQuotientForget T X_V A_V).left t0 := by
      rw [← hbaseV]; exact hsq_V0
    exact isTwoCartesian_swap (isTwoCartesian_of_iso_bottom i2.symm
      (isTwoCartesian_swap h1))
  have hopen_lift : ∀ (Tm : Scheme.{u}) (u : Tm ⟶ a.pair.openTorsor.E.left),
      ∃ w : (StackOver.ofAlgSpace (Over.mk
          (AlgSpace.ofScheme.map a.pair.quotient.hom))).X.toSchPseudofunctor.obj ⟨op Tm⟩,
        Nonempty ((j.left.app ⟨op Tm⟩).toFunctor.obj w ≅
          (kV.app ⟨op Tm⟩).toFunctor.obj ⟨⟨u ≫ a.pair.openTorsor.eps.left⟩⟩) := by
    obtain ⟨hcomm⟩ := coherentActionUnderlyingMap_comm_square T a.pair.openTorsor.eps
      X_U X_V A_U A_V hXU hXV hAU hAV f_j rfl
    obtain ⟨cell_j⟩ := hsq_j.twoCell
    intro Tm u
    let uR : (StackOver.ofAlgSpace
        (Over.mk (AlgSpace.ofScheme.map Ub.hom))).X.toSchPseudofunctor.obj ⟨op Tm⟩ :=
      ⟨⟨u⟩⟩
    let uE : (StackOver.ofSlice X_U.val X_U.property.1 X_U.property.2).X.toSchPseudofunctor.obj
        ⟨op Tm⟩ :=
      (eU_sch.left.app ⟨op Tm⟩).toFunctor.obj uR
    let kUu : (stackActionQuotient T X_U A_U).X.toSchPseudofunctor.obj ⟨op Tm⟩ :=
      (k_U.app ⟨op Tm⟩).toFunctor.obj uE
    letI : (eU.left.app ⟨op Tm⟩).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff eU.left).mp heU Tm
    let w : (StackOver.ofAlgSpace (Over.mk
        (AlgSpace.ofScheme.map a.pair.quotient.hom))).X.toSchPseudofunctor.obj ⟨op Tm⟩ :=
      (eU.left.app ⟨op Tm⟩).toFunctor.objPreimage kUu
    have hη := (eU.left.app ⟨op Tm⟩).toFunctor.objObjPreimageIso kUu
    refine ⟨w, ⟨?_⟩⟩
    let jqapp := (stackActionQuotientMap T X_U X_V A_U A_V f_j).left.app ⟨op Tm⟩
    let tVapp := t_V.app ⟨op Tm⟩
    let hcommApp := (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp hcomm ⟨op Tm⟩)).app uR
    let celljApp := (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp cell_j ⟨op Tm⟩)).app uE
    have hisoV := Classical.choice (hiso_V Tm
      ((eV_sch.left.app ⟨op Tm⟩).toFunctor.obj
        ⟨⟨u ≫ a.pair.openTorsor.eps.left⟩⟩))
    have h1 : jqapp.toFunctor.obj ((eU.left.app ⟨op Tm⟩).toFunctor.obj w) ≅
        jqapp.toFunctor.obj kUu :=
      jqapp.toFunctor.mapIso hη
    have h2 : jqapp.toFunctor.obj kUu ≅
        tVapp.toFunctor.obj ((eV_sch.left.app ⟨op Tm⟩).toFunctor.obj
          ⟨⟨u ≫ a.pair.openTorsor.eps.left⟩⟩) :=
      celljApp ≪≫ tVapp.toFunctor.mapIso hcommApp
    change (j.left.app ⟨op Tm⟩).toFunctor.obj w ≅
      (kY_V.app ⟨op Tm⟩).toFunctor.obj
        ((eV_sch.left.app ⟨op Tm⟩).toFunctor.obj
          ⟨⟨u ≫ a.pair.openTorsor.eps.left⟩⟩)
    exact h1 ≪≫ h2 ≪≫ hisoV.symm
  exact ⟨stackActionQuotient T X_Pt A_Pt, stackActionQuotient T X_V A_V,
    stackActionQuotientMap T X_V X_Pt A_V A_Pt f_p, j,
    stackActionQuotientForget T X_Pt A_Pt, inv, kV, t0,
    hpBT, hj, hft, ⟨c1⟩, ⟨c2⟩, hcell, hsq_V, ht0, hopen_lift⟩

end HodgeAtoms.Stack
