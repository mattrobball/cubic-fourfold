module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_degree_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_injective.chart_cover_factorisation
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
import TauCeti.AlgebraicGeometry.RelativeSpec.Unit
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Sections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.DirectSum
import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Basic

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

/-- Pulling a degree-one form back along an open immersion transposes, on adjoints,
to composing the adjoint with pullback of regular functions along the immersion. -/
private theorem aux_pullback_adjoint {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (J : yoneda.obj (Over.mk i.normalConeToBase : Over U) ⟶
      LinearForms i.conormal.obj (UnitModule U))
    {T : Over U} {S : Scheme.{u}} (ι : S ⟶ T.left) (hw : ι ≫ T.hom = (Over.mk (ι ≫ T.hom)).hom)
    (c : T ⟶ Over.mk i.normalConeToBase) :
    (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
        (i.conormalObjIsoPullbackKer.inv ≫
          (Scheme.Modules.pullbackPushforwardAdjunction (Over.mk (ι ≫ T.hom)).hom).homEquiv _ _
            (J.app (op (Over.mk (ι ≫ T.hom))) (Over.homMk ι rfl ≫ c) ≫
              (Scheme.Modules.pullbackObjUnitIso (Over.mk (ι ≫ T.hom)).hom).hom)) =
      (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
        (i.conormalObjIsoPullbackKer.inv ≫
          (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _
            (J.app (op T) c ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom)) ≫
        (Scheme.Modules.pushforward i).map
          (Scheme.Hom.pushforwardStructureAlgebraMap ι hw).hom.hom := by
  set m : (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) :=
    J.app (op T) c with hm
  set m' := (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _
    (m ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom) with hm'
  set m'' := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
    (i.conormalObjIsoPullbackKer.inv ≫ m') with hm''
  set f : Over.mk (ι ≫ T.hom) ⟶ T := Over.homMk ι rfl with hf
  have hnat : J.app (op (Over.mk (ι ≫ T.hom))) (f ≫ c) =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor) (f₁ := T.hom) (f₂ := T.hom)
        m ι (Over.mk (ι ≫ T.hom)).hom (Over.mk (ι ≫ T.hom)).hom hw hw := by
    have h2 := congrArg (fun ψ => ψ c) (J.naturality f.op)
    exact h2.trans rfl
  have hcancel : (Scheme.Modules.pullbackComp ι T.hom).hom.app (𝟙_ U.Modules) ≫
      ((Scheme.Modules.pullbackComp ι T.hom).inv.app (𝟙_ U.Modules) ≫
        ((Scheme.Modules.pullback ι).map (Scheme.Modules.pullbackObjUnitIso T.hom).hom ≫
          (Scheme.Modules.pullbackObjUnitIso ι).hom)) =
    ((Scheme.Modules.pullback ι).map (Scheme.Modules.pullbackObjUnitIso T.hom).hom ≫
      (Scheme.Modules.pullbackObjUnitIso ι).hom) := by
    rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  have htail : (Scheme.Modules.pullback ι).map m ≫
      (Scheme.Modules.pullbackComp ι T.hom).hom.app (𝟙_ U.Modules) ≫
        (Scheme.Modules.pullbackCongr hw).hom.app (𝟙_ U.Modules) ≫
          (Scheme.Modules.pullbackObjUnitIso (Over.mk (ι ≫ T.hom)).hom).hom =
    (Scheme.Modules.pullback ι).map (m ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom) ≫
      (Scheme.Modules.pullbackObjUnitIso ι).hom := by
    rw [Functor.map_comp, Scheme.Modules.pullbackObjUnitIso_congr hw,
      ← Scheme.Modules.pullbackObjUnitIso_comp ι T.hom, hcancel]
    exact (Category.assoc _ _ _).symm
  have hpiece : (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
      (i.conormalObjIsoPullbackKer.inv ≫
        (Scheme.Modules.pullbackPushforwardAdjunction (Over.mk (ι ≫ T.hom)).hom).homEquiv _ _
          (J.app (op (Over.mk (ι ≫ T.hom))) (f ≫ c) ≫
            (Scheme.Modules.pullbackObjUnitIso (Over.mk (ι ≫ T.hom)).hom).hom)) =
    m'' ≫ (Scheme.Modules.pushforward i).map
      (Scheme.Hom.pushforwardStructureAlgebraMap ι hw).hom.hom := by
    rw [hnat, TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor_pullHom m ι
      (Over.mk (ι ≫ T.hom)).hom (Over.mk (ι ≫ T.hom)).hom hw hw]
    have hassoc :
        ((Scheme.Modules.pullbackCongr hw).inv.app i.conormal.obj ≫
          (Scheme.Modules.pullbackComp ι T.hom).inv.app i.conormal.obj ≫
            (Scheme.Modules.pullback ι).map m ≫
              (Scheme.Modules.pullbackComp ι T.hom).hom.app (𝟙_ U.Modules) ≫
                (Scheme.Modules.pullbackCongr hw).hom.app (𝟙_ U.Modules)) ≫
      (Scheme.Modules.pullbackObjUnitIso (Over.mk (ι ≫ T.hom)).hom).hom =
      (Scheme.Modules.pullbackCongr hw).inv.app i.conormal.obj ≫
        ((Scheme.Modules.pullbackComp ι T.hom).inv.app i.conormal.obj ≫
          ((Scheme.Modules.pullback ι).map m ≫
            ((Scheme.Modules.pullbackComp ι T.hom).hom.app (𝟙_ U.Modules) ≫
              ((Scheme.Modules.pullbackCongr hw).hom.app (𝟙_ U.Modules) ≫
                (Scheme.Modules.pullbackObjUnitIso (Over.mk (ι ≫ T.hom)).hom).hom)))) := rfl
    have hstepA := congrArg (fun w => (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
      (i.conormalObjIsoPullbackKer.inv ≫
        (Scheme.Modules.pullbackPushforwardAdjunction (Over.mk (ι ≫ T.hom)).hom).homEquiv _ _ w)) hassoc
    have hstepB := congrArg (fun w => (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
      (i.conormalObjIsoPullbackKer.inv ≫
        (Scheme.Modules.pullbackPushforwardAdjunction (Over.mk (ι ≫ T.hom)).hom).homEquiv _ _
          ((Scheme.Modules.pullbackCongr hw).inv.app i.conormal.obj ≫
            ((Scheme.Modules.pullbackComp ι T.hom).inv.app i.conormal.obj ≫ w)))) htail
    have htrans : (Scheme.Modules.pullbackPushforwardAdjunction (Over.mk (ι ≫ T.hom)).hom).homEquiv _ _
        ((Scheme.Modules.pullbackCongr hw).inv.app i.conormal.obj ≫
          ((Scheme.Modules.pullbackComp ι T.hom).inv.app i.conormal.obj ≫
            ((Scheme.Modules.pullback ι).map
              (m ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom) ≫
                (Scheme.Modules.pullbackObjUnitIso ι).hom))) =
      (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _
        (m ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom) ≫
        (Scheme.Hom.pushforwardStructureAlgebraMap ι hw).hom.hom :=
      AlgebraicGeometry.Scheme.Hom.pullbackPushforwardAdjunction_homEquiv_pullback_map ι hw
        i.conormal.obj (m ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom)
    exact Eq.trans hstepA (Eq.trans hstepB (Eq.trans
      (congrArg (fun w => (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
        (i.conormalObjIsoPullbackKer.inv ≫ w)) htrans) (by
      rw [← hm']
      exact Adjunction.homEquiv_naturality_right
        (adj := Scheme.Modules.pullbackPushforwardAdjunction i)
        (f := (Scheme.Hom.conormalObjIsoPullbackKer i).inv ≫ m')
        (g := (Scheme.Hom.pushforwardStructureAlgebraMap ι hw).hom.hom))))
  exact hpiece

/-- Transport of a section of an ideal sheaf along an equality of ideal sheaves. -/
private theorem aux_eqToHom_sectionMk {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I = J)
    (h' : I.sheaf = J.sheaf) (V : X.Opens) (s : Γ(X, V)) (hs : s ∈ I.sections V)
    (ht : s ∈ J.sections V) :
    Scheme.Modules.Hom.app (eqToHom h') V (I.sectionMk s hs) = J.sectionMk s ht := by
  subst h
  simp

/-- A morphism over `X` into a relative spectrum which factors through an affine chart
pulls a section of the algebra back along the chart map. -/
private theorem aux_relativeSpec_chart_app {X T : Scheme.{u}} (A : CommMon X.Modules)
    [A.X.IsQuasicoherent] (g : T ⟶ X) (h : T ⟶ A.relativeSpec)
    (hh : h ≫ A.relativeSpecToBase = g) (V : X.AffineZariskiSite)
    (χ : T ⟶ Spec (CommRingCat.of Γ(A.X, V.toOpens)))
    (hfac : h = χ ≫ A.relativeSpecCover.f V) (a : Γ(A.X, V.toOpens)) :
    Scheme.Modules.Hom.app (A.relativeSpecHomEquiv g ⟨h, hh⟩).hom.hom V.toOpens a =
      T.presheaf.map (g ⁻¹ᵁ V.toOpens).leTop.op
        (χ.appTop ((Scheme.ΓSpecIso _).inv a)) := by
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = A.relativeSpecHomEquiv g ⟨h, hh⟩ := ⟨_, rfl⟩
  rw [← hφ]
  have hl : CommMon.relativeSpecLift φ = h := by
    have := congrArg Subtype.val ((A.relativeSpecHomEquiv g).symm_apply_apply ⟨h, hh⟩)
    rwa [CommMon.relativeSpecHomEquiv_symm_apply_coe, ← hφ] at this
  have h1 := CommMon.ι_relativeSpecLift φ V
  rw [hl, hfac] at h1
  have h2 := (cancel_mono (A.relativeSpecCover.f V)).1
    ((Category.assoc _ _ _).trans (h1.trans (Category.assoc _ _ _).symm))
  have h3 : (g ⁻¹ᵁ V.toOpens).ι.appTop (χ.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of Γ(A.X, V.toOpens))).inv a)) =
      (g ⁻¹ᵁ V.toOpens).topIso.inv ((g.pushforwardStructureAlgebraSectionsRingEquiv V.toOpens)
        (CommMon.sectionsAlgHom φ V.toOpens a)) := by
    refine (congrArg (fun f => f.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of Γ(A.X, V.toOpens))).inv a)) h2).trans ?_
    have h6 : (Spec.map (CommRingCat.ofHom
          ((g.pushforwardStructureAlgebraSectionsRingEquiv V.toOpens).toRingHom.comp
            (CommMon.sectionsAlgHom φ V.toOpens).toRingHom))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of Γ(A.X, V.toOpens))).inv a) =
        (Scheme.ΓSpecIso _).inv ((g.pushforwardStructureAlgebraSectionsRingEquiv V.toOpens)
          (CommMon.sectionsAlgHom φ V.toOpens a)) := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
      rfl
    refine (congrArg ((g ⁻¹ᵁ V.toOpens).toSpecΓ.appTop) h6).trans ?_
    rw [Scheme.Opens.toSpecΓ_appTop, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  have h4 := congrArg ((g ⁻¹ᵁ V.toOpens).topIso.hom) h3
  rw [Iso.inv_hom_id_apply] at h4
  have h5 : (g ⁻¹ᵁ V.toOpens).topIso.hom
        ((g ⁻¹ᵁ V.toOpens).ι.appTop (χ.appTop ((Scheme.ΓSpecIso _).inv a))) =
      T.presheaf.map (g ⁻¹ᵁ V.toOpens).leTop.op
        (χ.appTop ((Scheme.ΓSpecIso _).inv a)) := by
    rw [Scheme.Opens.topIso_hom, Scheme.Opens.ι_appTop]
    refine (ConcreteCategory.comp_apply _ _ _).symm.trans ?_
    exact ConcreteCategory.congr_hom ((T.presheaf.map_comp _ _).symm.trans
      (congrArg T.presheaf.map (Subsingleton.elim _ _))) _
  rw [h5] at h4
  refine Eq.trans ?_ h4.symm
  change _ = (g.pushforwardStructureAlgebraSectionsRingEquiv V.toOpens)
    (CommMon.sectionsAlgHom φ V.toOpens a)
  rw [Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply, CommMon.sectionsAlgHom_apply]

/-- Evaluation of the algebra map of a chart-factored point on a degree-one section, for
two equal graded algebras. -/
private theorem aux_relativeSpec_eval {X T : Scheme.{u}}
    (A B : GradedQuasicoherentAlgebra X) (hA : A = B) (g : T ⟶ X)
    (h : T ⟶ (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj A).obj.relativeSpec)
    (hh : h ≫ (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj A).obj.relativeSpecToBase = g)
    (V : X.AffineZariskiSite)
    (χ : T ⟶ Spec (CommRingCat.of
      Γ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj.X, V.toOpens)))
    (heq : (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj A).obj.relativeSpec =
      (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj.relativeSpec)
    (hfac : h ≫ eqToHom heq = χ ≫
      (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj.relativeSpecCover.f V)
    (hX : A.obj.X 1 = B.obj.X 1) (s : Γ(A.obj.X 1, V.toOpens))
    (r : Γ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj.X, V.toOpens))
    (hr : Scheme.Modules.Hom.app (GradedQuasicoherentAlgebra.ιTotal B 1) V.toOpens
      (Scheme.Modules.Hom.app (eqToHom hX) V.toOpens s) = r) :
    Scheme.Modules.Hom.app
        ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj A).obj.relativeSpecHomEquiv g
          ⟨h, hh⟩).hom.hom V.toOpens
        (Scheme.Modules.Hom.app (GradedQuasicoherentAlgebra.ιTotal A 1) V.toOpens s) =
      T.presheaf.map (g ⁻¹ᵁ V.toOpens).leTop.op
        (χ.appTop ((Scheme.ΓSpecIso _).inv r)) := by
  subst hA
  have hfac' : h = χ ≫
      (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj A).obj.relativeSpecCover.f V := by
    simpa using hfac
  have hr' : Scheme.Modules.Hom.app (GradedQuasicoherentAlgebra.ιTotal A 1) V.toOpens s = r := by
    simpa using hr
  rw [hr']
  exact aux_relativeSpec_chart_app _ g h hh V χ hfac' r

/-- Reassociation of a composite with transports at both ends. -/
private theorem aux_assoc_eqToHom {C : Type*} [Category C] {a b c d e f g h k l : C}
    (x : a ⟶ b) (y₁ : b ⟶ c) (y₂ : c ⟶ d) (y₃ : d ⟶ e) (h₁ : e = f) (h₂ : f = g)
    (h₃ : g = h) (h₄ : h = k) (h₅ : e = l) (h₆ : l = k) :
    (x ≫ (y₁ ≫ y₂ ≫ y₃ ≫ eqToHom h₁) ≫ eqToHom h₂) ≫ eqToHom h₃ ≫ eqToHom h₄ =
      x ≫ (y₁ ≫ y₂ ≫ y₃) ≫ eqToHom h₅ ≫ eqToHom h₆ := by
  subst h₁ h₂ h₃ h₄ h₅
  simp

/-- Pulling a section back along `i = j ≫ c` and applying the pullback of `φ` is pulling
back along `j` the image under `φ` of its pullback along `c`. -/
private theorem aux_pullback_factor {U P Q : Scheme.{u}} (i : U ⟶ P) (j : U ⟶ Q) (c : Q ⟶ P)
    (hjc : j ≫ c = i) (M : P.Modules) (N : Q.Modules)
    (φ : (Scheme.Modules.pullback c).obj M ⟶ N) (W : P.Opens) (V : U.Opens)
    (hV : V ≤ i ⁻¹ᵁ W) (hV' : V ≤ j ⁻¹ᵁ (c ⁻¹ᵁ W)) (s : Γ(M, W)) (s' : Γ(N, c ⁻¹ᵁ W))
    (hs : Scheme.Modules.Hom.app φ (c ⁻¹ᵁ W)
      (c.pullbackSectionsLE M W (c ⁻¹ᵁ W) le_rfl s) = s') :
    Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr hjc).inv.app M ≫
        (Scheme.Modules.pullbackComp j c).inv.app M ≫ (Scheme.Modules.pullback j).map φ) V
        (i.pullbackSectionsLE M W V hV s) =
      j.pullbackSectionsLE N (c ⁻¹ᵁ W) V hV' s' := by
  subst hjc
  subst hs
  have h : (Scheme.Modules.pullbackCongr (rfl : j ≫ c = j ≫ c)).inv.app M = 𝟙 _ := by
    simp [Scheme.Modules.pullbackCongr]
  rw [h, Category.id_comp]
  exact Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE c M W j (c ⁻¹ᵁ W)
    le_rfl φ hV' s

/-- On an affine chart of the ambient scheme, the pullback of a degree-one element of the ideal,
read in the normal cone algebra, is its associated-graded class. -/
private theorem aux_chart_degree_one {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (W : P.affineOpens) (x : ↥(i.ker.ideal W ^ 1))
    (e : CommRingCat.of (i.ker.ideal W).AssociatedGraded ≅ CommRingCat.of
      Γ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
          ((GradedQuasicoherentAlgebra.pullback i.liftCoborder).obj
            i.liftCoborder.ker.reesAlgebra)).obj.X,
        i.liftCoborder ⁻¹ᵁ (i.coborderRange.ι ⁻¹ᵁ W.1)))
    (hemk : ∀ (n : ℕ) (x : ↥(i.ker.ideal W ^ n))
      (p : reesAlgebra (i.liftCoborder.ker.ideal
        ⟨i.coborderRange.ι ⁻¹ᵁ W.1, W.2.preimage i.coborderRange.ι⟩)),
      (p : Polynomial Γ(i.coborderRange, i.coborderRange.ι ⁻¹ᵁ W.1)) =
          Polynomial.monomial n (i.coborderRange.ι.app W.1 (x : Γ(P, W.1))) →
        e.hom (Ideal.AssociatedGraded.mk _ n x) =
          GradedQuasicoherentAlgebra.gradedSectionsEquiv
            ((GradedQuasicoherentAlgebra.pullback i.liftCoborder).obj
              i.liftCoborder.ker.reesAlgebra)
            (i.liftCoborder ⁻¹ᵁ (i.coborderRange.ι ⁻¹ᵁ W.1))
            ((W.2.preimage i.coborderRange.ι).preimage i.liftCoborder)
            (GradedQuasicoherentAlgebra.pullbackGradedSections i.liftCoborder
              i.liftCoborder.ker.reesAlgebra
              (le_refl (i.liftCoborder ⁻¹ᵁ (i.coborderRange.ι ⁻¹ᵁ W.1)))
              ((i.liftCoborder.ker.reesAlgebraSectionsEquiv
                (W.2.preimage i.coborderRange.ι)).symm p)))
    (hcon : i.conormal.obj = i.normalConeAlgebra.obj.X 1)
    (hX : i.normalConeAlgebra.obj.X 1 =
      ((GradedQuasicoherentAlgebra.pullback i.liftCoborder).obj
        i.liftCoborder.ker.reesAlgebra).obj.X 1)
    (hle : i.liftCoborder ⁻¹ᵁ (i.coborderRange.ι ⁻¹ᵁ W.1) ≤ i ⁻¹ᵁ W.1)
    (hx : (x : Γ(P, W.1)) ∈ i.ker.sections W.1) :
    Scheme.Modules.Hom.app (GradedQuasicoherentAlgebra.ιTotal
          ((GradedQuasicoherentAlgebra.pullback i.liftCoborder).obj
            i.liftCoborder.ker.reesAlgebra) 1)
        (i.liftCoborder ⁻¹ᵁ (i.coborderRange.ι ⁻¹ᵁ W.1))
        (Scheme.Modules.Hom.app (eqToHom hX) (i.liftCoborder ⁻¹ᵁ (i.coborderRange.ι ⁻¹ᵁ W.1))
          (Scheme.Modules.Hom.app (eqToHom hcon)
            (i.liftCoborder ⁻¹ᵁ (i.coborderRange.ι ⁻¹ᵁ W.1))
            (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv
              (i.liftCoborder ⁻¹ᵁ (i.coborderRange.ι ⁻¹ᵁ W.1))
              (i.pullbackSectionsLE i.ker.sheaf W.1
                (i.liftCoborder ⁻¹ᵁ (i.coborderRange.ι ⁻¹ᵁ W.1)) hle
                (i.ker.sectionMk (x : Γ(P, W.1)) hx))))) =
      e.hom (Ideal.AssociatedGraded.mk _ 1 x) := by
  let j := i.liftCoborder
  let c := i.coborderRange.ι
  let B := (GradedQuasicoherentAlgebra.pullback j).obj j.ker.reesAlgebra
  let V0 : U.Opens := j ⁻¹ᵁ (c ⁻¹ᵁ W.1)
  have haff : IsAffineOpen V0 := (W.2.preimage c).preimage j
  have hxpow : (x : Γ(P, W.1)) ∈ (i.ker ^ 1).sections W.1 := by
    rw [pow_one]
    exact hx
  have hI : (i.ker ^ 1).comap c = j.ker ^ 1 := by
    change _ = i.liftCoborder.ker ^ 1
    rw [i.ker_liftCoborder, ← Scheme.IdealSheafData.comap_pow]
  have hIs : ((i.ker ^ 1).comap c).sheaf = (j.ker ^ 1).sheaf :=
    congrArg Scheme.IdealSheafData.sheaf hI
  have h1s : i.ker.sheaf = (i.ker ^ 1).sheaf := by rw [pow_one]
  have hmemc := Scheme.IdealSheafData.app_mem_sections_comap (i.ker ^ 1) c hxpow
  have hmemj : c.app W.1 (x : Γ(P, W.1)) ∈ (j.ker ^ 1).sections (c ⁻¹ᵁ W.1) := hI ▸ hmemc
  set s_p : Γ((j.ker ^ 1).sheaf, c ⁻¹ᵁ W.1) :=
    (j.ker ^ 1).sectionMk (c.app W.1 (x : Γ(P, W.1))) hmemj with hs_p
  have hXr : j.ker.reesAlgebra.obj.X 1 = (j.ker ^ 1).sheaf :=
    congrFun j.ker.reesAlgebra_obj_X 1
  set s_p' : Γ(j.ker.reesAlgebra.obj.X 1, c ⁻¹ᵁ W.1) :=
    Scheme.Modules.Hom.app (eqToHom hXr.symm) (c ⁻¹ᵁ W.1) s_p with hs_p'
  have hmem1 : c.app W.1 (x : Γ(P, W.1)) ∈
      j.ker.ideal ⟨c ⁻¹ᵁ W.1, W.2.preimage c⟩ := by
    have h := hmemj
    rw [(j.ker ^ 1).sections_eq_ideal ⟨c ⁻¹ᵁ W.1, W.2.preimage c⟩, pow_one] at h
    exact h
  set p : reesAlgebra (j.ker.ideal ⟨c ⁻¹ᵁ W.1, W.2.preimage c⟩) :=
    ⟨Polynomial.monomial 1 (c.app W.1 (x : Γ(P, W.1))),
      reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact hmem1)⟩ with hpdef
  have hp : (p : Polynomial Γ(i.coborderRange, c ⁻¹ᵁ W.1)) =
      Polynomial.monomial 1 (c.app W.1 (x : Γ(P, W.1))) := rfl
  have hsymm : (j.ker.reesAlgebraSectionsEquiv (W.2.preimage c)).symm p =
      DirectSum.of (fun n => Γ(j.ker.reesAlgebra.obj.X n, c ⁻¹ᵁ W.1)) 1 s_p' := by
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [Scheme.IdealSheafData.coe_reesAlgebraSectionsEquiv_of, hp, hs_p',
      Scheme.Modules.eqToHom_app_eqToHom_symm_app, hs_p,
      Scheme.IdealSheafData.sheafι_app_sectionMk]
  set t : Γ(B.obj.X 1, V0) :=
    Scheme.Modules.Hom.app
      (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X j j.ker.reesAlgebra 1).symm) V0
      (j.pullbackSectionsLE (j.ker.reesAlgebra.obj.X 1) (c ⁻¹ᵁ W.1) V0 le_rfl s_p') with ht
  have hD : (GradedQuasicoherentAlgebra.ιTotal B 1).app V0 t =
      e.hom (Ideal.AssociatedGraded.mk _ 1 x) := by
    refine Eq.trans ?_ (hemk 1 x p hp).symm
    rw [hsymm, GradedQuasicoherentAlgebra.pullbackGradedSections_of]
    exact (GradedQuasicoherentAlgebra.gradedSectionsEquiv B V0 haff).symm_apply_eq.mp
      (GradedQuasicoherentAlgebra.gradedSectionsEquiv_symm_ιTotal_app B V0 haff 1 t)
  have h1 : Scheme.Modules.Hom.app ((Scheme.Modules.pullback i).map (eqToHom h1s)) V0
        (i.pullbackSectionsLE i.ker.sheaf W.1 V0 hle (i.ker.sectionMk (x : Γ(P, W.1)) hx)) =
      i.pullbackSectionsLE (i.ker ^ 1).sheaf W.1 V0 hle
        ((i.ker ^ 1).sectionMk (x : Γ(P, W.1)) hxpow) := by
    refine (Scheme.Hom.pullbackSectionsLE_naturality i _ W.1 V0 hle (eqToHom h1s) _).trans ?_
    exact congrArg _ (aux_eqToHom_sectionMk (pow_one i.ker).symm h1s W.1 _ hx hxpow)
  have h4a : Scheme.Modules.Hom.app ((i.ker ^ 1).pullbackSheafHom c) (c ⁻¹ᵁ W.1)
        (c.pullbackSectionsLE (i.ker ^ 1).sheaf W.1 (c ⁻¹ᵁ W.1) le_rfl
          ((i.ker ^ 1).sectionMk (x : Γ(P, W.1)) hxpow)) =
      ((i.ker ^ 1).comap c).sectionMk (c.app W.1 (x : Γ(P, W.1))) hmemc := by
    rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSections_apply]
    refine (Scheme.IdealSheafData.pullbackSheafHom_app_unit_app (i.ker ^ 1) c W.1 _).trans ?_
    simp only [Scheme.IdealSheafData.sheafι_app_sectionMk]
  have h4 := aux_pullback_factor i j c i.liftCoborder_ι (i.ker ^ 1).sheaf
    ((i.ker ^ 1).comap c).sheaf ((i.ker ^ 1).pullbackSheafHom c) W.1 V0 hle le_rfl _ _ h4a
  have h5 : Scheme.Modules.Hom.app ((Scheme.Modules.pullback j).map (eqToHom hIs)) V0
        (j.pullbackSectionsLE ((i.ker ^ 1).comap c).sheaf (c ⁻¹ᵁ W.1) V0 le_rfl
          (((i.ker ^ 1).comap c).sectionMk (c.app W.1 (x : Γ(P, W.1))) hmemc)) =
      j.pullbackSectionsLE (j.ker ^ 1).sheaf (c ⁻¹ᵁ W.1) V0 le_rfl s_p := by
    refine (Scheme.Hom.pullbackSectionsLE_naturality j _ (c ⁻¹ᵁ W.1) V0 le_rfl
      (eqToHom hIs) _).trans ?_
    exact congrArg _ (aux_eqToHom_sectionMk hI hIs _ _ hmemc hmemj)
  have hXB : (Scheme.Modules.pullback j).obj (j.ker ^ 1).sheaf = B.obj.X 1 := by
    rw [GradedQuasicoherentAlgebra.pullback_obj_obj_X, hXr]
  have ht' : t = Scheme.Modules.Hom.app (eqToHom hXB) V0
      (j.pullbackSectionsLE (j.ker ^ 1).sheaf (c ⁻¹ᵁ W.1) V0 le_rfl s_p) := by
    have hn : j.pullbackSectionsLE (j.ker.reesAlgebra.obj.X 1) (c ⁻¹ᵁ W.1) V0 le_rfl s_p' =
        Scheme.Modules.Hom.app ((Scheme.Modules.pullback j).map (eqToHom hXr.symm)) V0
          (j.pullbackSectionsLE (j.ker ^ 1).sheaf (c ⁻¹ᵁ W.1) V0 le_rfl s_p) :=
      (Scheme.Hom.pullbackSectionsLE_naturality j _ (c ⁻¹ᵁ W.1) V0 le_rfl
        (eqToHom hXr.symm) s_p).symm
    rw [ht, hn, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      eqToHom_map, eqToHom_trans]
  have hm : i.conormalObjIsoPullbackKer.inv ≫ eqToHom hcon ≫ eqToHom hX =
      (Scheme.Modules.pullback i).map (eqToHom h1s) ≫
        ((Scheme.Modules.pullbackCongr i.liftCoborder_ι).inv.app (i.ker ^ 1).sheaf ≫
          (Scheme.Modules.pullbackComp j c).inv.app (i.ker ^ 1).sheaf ≫
          (Scheme.Modules.pullback j).map ((i.ker ^ 1).pullbackSheafHom c)) ≫
        (Scheme.Modules.pullback j).map (eqToHom hIs) ≫ eqToHom hXB := by
    rw [i.conormalObjIsoPullbackKer_inv, i.normalConeAlgebraObjXIsoPullbackKerPow_inv]
    rw [eqToHom_map (Scheme.Modules.pullback i), eqToHom_map (Scheme.Modules.pullback j)]
    exact aux_assoc_eqToHom _ _ _ _ _ _ _ _ _ _
  have hs : Scheme.Modules.Hom.app (eqToHom hX) V0
        (Scheme.Modules.Hom.app (eqToHom hcon) V0
          (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv V0
            (i.pullbackSectionsLE i.ker.sheaf W.1 V0 hle
              (i.ker.sectionMk (x : Γ(P, W.1)) hx)))) = t := by
    have h0 := congrArg (fun f => Scheme.Modules.Hom.app f V0
      (i.pullbackSectionsLE i.ker.sheaf W.1 V0 hle (i.ker.sectionMk (x : Γ(P, W.1)) hx))) hm
    refine h0.trans ?_
    refine (congrArg (fun y => Scheme.Modules.Hom.app (eqToHom hXB) V0
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullback j).map (eqToHom hIs)) V0
        (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr i.liftCoborder_ι).inv.app
            (i.ker ^ 1).sheaf ≫
          (Scheme.Modules.pullbackComp j c).inv.app (i.ker ^ 1).sheaf ≫
          (Scheme.Modules.pullback j).map ((i.ker ^ 1).pullbackSheafHom c)) V0 y))) h1).trans ?_
    refine (congrArg (fun y => Scheme.Modules.Hom.app (eqToHom hXB) V0
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullback j).map (eqToHom hIs)) V0 y)) h4).trans ?_
    exact (congrArg (fun y => Scheme.Modules.Hom.app (eqToHom hXB) V0 y) h5).trans ht'.symm
  exact (congrArg _ hs).trans hD

set_option backward.isDefEq.respectTransparency false in
/-- The chart evaluation law for the canonical (native) degree-one map, for the
canonical comparison `normalConeAmbientGluingIso i`. -/
private theorem aux_canon_chart {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (T : Over U) (d : T ⟶ Over.mk i.normalConeToBase) (W : P.affineOpens)
    (χ : T.left ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded))
    (hd : d.left ≫ (HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫
        pullback.fst
          (Scheme.AffineZariskiSite.relativeGluingData
            (gradedStructureMap_coequifibered i.ker)).toBase i =
      χ ≫ (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).cover.f W)
    (x : ↥(i.ker.ideal W ^ 1)) :
    let g := T.hom
    let m : (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) :=
      (normalConeCanonicalDegreeOne i).app (op T) d
    let m' := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (m ≫ (Scheme.Modules.pullbackObjUnitIso g).hom)
    let m'' := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
      (i.conormalObjIsoPullbackKer.inv ≫ m')
    let xI := i.ker.sectionMk (x : Γ(P, W.1))
      (by simpa only [Scheme.IdealSheafData.sections_eq_ideal, pow_one] using x.property)
    m''.app W.1 xI =
      T.left.presheaf.map (g ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op
        (χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x))) := by
  dsimp only
  set m : (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) :=
    (normalConeCanonicalDegreeOne i).app (op T) d with hm
  set m' := (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _
    (m ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom) with hm'
  set m'' := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
    (i.conormalObjIsoPullbackKer.inv ≫ m') with hm''
  set xI := i.ker.sectionMk (x : Γ(P, W.1))
    (by simpa only [Scheme.IdealSheafData.sections_eq_ideal, pow_one] using x.property) with hxI
  set sbar := (Scheme.ΓSpecIso (CommRingCat.of (i.ker.ideal W).AssociatedGraded)).inv
    (Ideal.AssociatedGraded.mk _ 1 x) with hsbar
  set j := i.liftCoborder with hj
  set c := i.coborderRange.ι with hc
  set B := (GradedQuasicoherentAlgebra.pullback j).obj j.ker.reesAlgebra with hB
  set V0 : U.Opens := j ⁻¹ᵁ (c ⁻¹ᵁ W.1) with hV0
  have hopen : i ⁻¹ᵁ W.1 = V0 := by
    rw [← i.liftCoborder_ι, Scheme.Hom.comp_preimage]
  have hspec := HodgeAtoms.normalConeAmbientComparison_spec i
  dsimp only at hspec
  obtain ⟨mIso, hmIso1, hmIso2, hchart⟩ := hspec
  set D0 := (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj with hD0
  obtain ⟨e, hechart, hemk⟩ := hchart ⟨W.1, W.2⟩
  set φtot : ((symmetricAlgebra U).obj i.conormal).obj.X ⟶
      ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
        i.normalConeAlgebra).obj).X :=
    (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map
      i.symmetricAlgebraToNormalConeAlgebra).hom.hom.hom with hφtot
  set Ad : ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
        i.normalConeAlgebra).obj) ⟶ Scheme.Hom.pushforwardStructureAlgebra T.hom :=
    ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
      i.normalConeAlgebra).obj.relativeSpecHomEquiv T.hom ⟨d.left, d.w⟩) with hAd
  have hm'eq : m' = symmetricAlgebraι i.conormal ≫ φtot ≫ Ad.hom.hom := by
    rw [hm', hm, normalConeCanonicalDegreeOne_app, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, relativeSpecSymmetricAlgebraPullbackHomEquiv_apply]
    erw [Equiv.apply_symm_apply]
    rw [relativeSpecSymmetricAlgebraHomEquiv_apply]
    congr 1
    have hpt : (⟨(d ≫ (MorphismProperty.Over.forget _ _ U).map
        i.normalConeToNormalSheafOver).left,
        Over.w (d ≫ (MorphismProperty.Over.forget _ _ U).map
          i.normalConeToNormalSheafOver)⟩ :
        {t // t ≫ ((symmetricAlgebra U).obj i.conormal).obj.relativeSpecToBase = T.hom}) =
      ⟨d.left ≫ CommMon.relativeSpecMap
        (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map
          i.symmetricAlgebraToNormalConeAlgebra).hom, by
        rw [Category.assoc, CommMon.relativeSpecMap_relativeSpecToBase]
        exact d.w⟩ := by
      apply Subtype.ext
      simp only [Over.comp_left]
      congr 1
      rw [show ((MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver).left =
          i.normalConeToNormalSheafOver.left from rfl,
        i.normalConeToNormalSheafOver_left, i.normalConeToNormalSheaf_eq_relativeSpecMap]
    rw [hpt]
    exact congrArg (fun ψ => ψ.hom.hom)
      (CommMon.relativeSpecHomEquiv_comp_relativeSpecMap
        (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map
          i.symmetricAlgebraToNormalConeAlgebra).hom ⟨d.left, d.w⟩)
  have hcon : i.conormal.obj = i.normalConeAlgebra.obj.X 1 := by
    rw [i.conormal_obj, i.normalConeAlgebra_obj_X, pow_one]
  have hιφ : symmetricAlgebraι i.conormal ≫ φtot =
      eqToHom hcon ≫ GradedQuasicoherentAlgebra.ιTotal i.normalConeAlgebra 1 := by
    have h2 : (GradedQuasicoherentAlgebra.degreeOne.map
          i.symmetricAlgebraToNormalConeAlgebra).hom =
        ((gradedSymmetricAlgebraDegreeOneIso U).hom.app i.conormal).hom ≫
          (eqToHom i.conormal_eq_degreeOne).hom := by
      rw [i.degreeOne_map_symmetricAlgebraToNormalConeAlgebra]
      simp only [ObjectProperty.FullSubcategory.comp_hom]
    have hdeg1 : i.symmetricAlgebraToNormalConeAlgebra.hom.hom.hom 1 =
        eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
          ((gradedSymmetricAlgebra U).obj i.conormal) 1).symm ≫
          ((gradedSymmetricAlgebraDegreeOneIso U).hom.app i.conormal).hom ≫
            eqToHom hcon := by
      calc i.symmetricAlgebraToNormalConeAlgebra.hom.hom.hom 1
          = eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
              ((gradedSymmetricAlgebra U).obj i.conormal) 1).symm ≫
            ((GradedQuasicoherentAlgebra.degree 1).map
              i.symmetricAlgebraToNormalConeAlgebra).hom ≫
            eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj i.normalConeAlgebra 1) := by
            simp only [GradedQuasicoherentAlgebra.degree_map_hom, Category.assoc,
              eqToHom_trans, eqToHom_refl, Category.comp_id]
            rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
        _ = eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
              ((gradedSymmetricAlgebra U).obj i.conormal) 1).symm ≫
            ((gradedSymmetricAlgebraDegreeOneIso U).hom.app i.conormal).hom ≫
              (eqToHom i.conormal_eq_degreeOne).hom ≫
            eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj i.normalConeAlgebra 1) := by
            rw [h2, Category.assoc]
        _ = eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
              ((gradedSymmetricAlgebra U).obj i.conormal) 1).symm ≫
            ((gradedSymmetricAlgebraDegreeOneIso U).hom.app i.conormal).hom ≫
              eqToHom hcon := by
            congr 1
            have heqToHom_hom : ∀ {Y Z : QuasicoherentSheaf U} (h : Y = Z),
                (eqToHom h).hom =
                  eqToHom (congrArg (fun F : QuasicoherentSheaf U => F.obj) h) := by
              intro Y Z h
              subst h
              simp only [eqToHom_refl, ObjectProperty.FullSubcategory.id_hom]
            rw [heqToHom_hom, eqToHom_trans]
    have hcancel : ((gradedSymmetricAlgebraDegreeOneIso U).inv.app i.conormal).hom ≫
        ((gradedSymmetricAlgebraDegreeOneIso U).hom.app i.conormal).hom =
        𝟙 i.conormal.obj :=
      congrArg (fun φ => φ.hom)
        (Iso.inv_hom_id_app (gradedSymmetricAlgebraDegreeOneIso U) i.conormal)
    rw [hφtot, symmetricAlgebraι_def]
    repeat erw [Category.assoc]
    erw [GradedQuasicoherentAlgebra.ιTotal_toQuasicoherentAlgebra_map, hdeg1]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc ((gradedSymmetricAlgebraDegreeOneIso U).inv.app i.conormal).hom
      ((gradedSymmetricAlgebraDegreeOneIso U).hom.app i.conormal).hom _, hcancel]
    exact Category.id_comp _
  set ps : Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, i ⁻¹ᵁ W.1) :=
    i.pullbackSections i.ker.sheaf W.1 xI with hps
  set s1 : Γ(i.normalConeAlgebra.obj.X 1, i ⁻¹ᵁ W.1) :=
    Scheme.Modules.Hom.app (eqToHom hcon) (i ⁻¹ᵁ W.1)
      (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ W.1) ps) with hs1
  have hx1 : (x : Γ(P, W.1)) ∈ i.ker.sections W.1 := by
    simpa only [Scheme.IdealSheafData.sections_eq_ideal, pow_one] using x.property
  have hle : V0 ≤ i ⁻¹ᵁ W.1 := hopen.ge
  have hX : i.normalConeAlgebra.obj.X 1 = B.obj.X 1 :=
    congrArg (fun A : GradedQuasicoherentAlgebra U => A.obj.X 1) i.normalConeAlgebra_def
  have hDs := aux_chart_degree_one i W x e hemk hcon hX hle hx1
  have hcomp : d.left ≫ (eqToIso (HodgeAtoms.normalConeOverEqAmbientRelSpec i)).hom.left =
      (χ ≫ Spec.map e.inv) ≫ D0.relativeSpecCover.f
        ⟨V0, (W.2.preimage c).preimage j⟩ := by
    rw [← hmIso1, ← HodgeAtoms.normalConeAmbientGluingIso_spec i, Category.assoc]
    simp only [← Category.assoc]
    rw [Category.assoc (Over.Hom.left d), hd]
    simp only [Category.assoc]
    exact congrArg (χ ≫ ·) hechart.symm
  have hE0 : Ad.hom.hom.app V0
        (φtot.app V0 (Scheme.Modules.Hom.app (symmetricAlgebraι i.conormal) V0
          (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv V0
            (i.pullbackSectionsLE i.ker.sheaf W.1 V0 hle xI)))) =
      T.left.presheaf.map (T.hom ⁻¹ᵁ V0).leTop.op (χ.appTop sbar) := by
    have hsym : φtot.app V0 (Scheme.Modules.Hom.app (symmetricAlgebraι i.conormal) V0
          (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv V0
            (i.pullbackSectionsLE i.ker.sheaf W.1 V0 hle xI))) =
        Scheme.Modules.Hom.app (GradedQuasicoherentAlgebra.ιTotal i.normalConeAlgebra 1) V0
          (Scheme.Modules.Hom.app (eqToHom hcon) V0
            (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv V0
              (i.pullbackSectionsLE i.ker.sheaf W.1 V0 hle xI))) :=
      ConcreteCategory.congr_hom (congrArg (fun f => Scheme.Modules.Hom.app f V0) hιφ) _
    rw [hsym]
    have hsb : (Spec.map e.inv).appTop ((Scheme.ΓSpecIso _).inv
          (e.hom (Ideal.AssociatedGraded.mk _ 1 x))) =
        (Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x) := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
        ConcreteCategory.comp_apply, e.hom_inv_id_apply]
    have heval := aux_relativeSpec_eval i.normalConeAlgebra B i.normalConeAlgebra_def T.hom
      d.left d.w ⟨V0, (W.2.preimage c).preimage j⟩ (χ ≫ Spec.map e.inv)
      (congrArg (fun A => (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
        A).obj.relativeSpec) i.normalConeAlgebra_def)
      (by rw [eqToIso.hom, Over.eqToHom_left] at hcomp; exact hcomp) hX _ (e.hom (Ideal.AssociatedGraded.mk _ 1 x))
      hDs
    refine heval.trans ?_
    rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, hsb]
  have hE : Ad.hom.hom.app (i ⁻¹ᵁ W.1)
        (φtot.app (i ⁻¹ᵁ W.1) (Scheme.Modules.Hom.app (symmetricAlgebraι i.conormal) (i ⁻¹ᵁ W.1)
          (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ W.1) ps))) =
      T.left.presheaf.map (T.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op (χ.appTop sbar) := by
    have key : ∀ (V : U.Opens) (hV : V ≤ i ⁻¹ᵁ W.1), V = V0 →
        Ad.hom.hom.app V
          (φtot.app V (Scheme.Modules.Hom.app (symmetricAlgebraι i.conormal) V
            (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv V
              (i.pullbackSectionsLE i.ker.sheaf W.1 V hV xI)))) =
        T.left.presheaf.map (T.hom ⁻¹ᵁ V).leTop.op (χ.appTop sbar) := by
      intro V hV h
      subst h
      exact hE0
    have h := key (i ⁻¹ᵁ W.1) le_rfl hopen
    rwa [Scheme.Hom.pullbackSectionsLE_self] at h
  have e' : Scheme.Modules.Hom.app (i.conormalObjIsoPullbackKer.inv ≫
        symmetricAlgebraι i.conormal ≫ φtot ≫ Ad.hom.hom) (i ⁻¹ᵁ W.1) ps =
      Ad.hom.hom.app (i ⁻¹ᵁ W.1) (φtot.app (i ⁻¹ᵁ W.1)
        (Scheme.Modules.Hom.app (symmetricAlgebraι i.conormal) (i ⁻¹ᵁ W.1)
          (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ W.1) ps))) := by
    erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply, ← hps, hm'eq]
  exact e'.trans hE

/-- A degree-one form is determined by the chart evaluation law for any gluing
comparison `e`: two natural transformations satisfying the law agree at every point. -/
theorem normalConeDegreeOne_eq_of_chart_eval {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (e : (Over.mk i.normalConeToBase : Over U) ≅ Over.mk
      (pullback.snd
        (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered i.ker)).toBase i))
    (J₁ J₂ : yoneda.obj (Over.mk i.normalConeToBase : Over U) ⟶
      LinearForms i.conormal.obj (UnitModule U))
    (h₁ : ∀ (T : Over U) (c : T ⟶ Over.mk i.normalConeToBase) (W : P.affineOpens)
      (χ : T.left ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded)),
      c.left ≫ e.hom.left ≫
          pullback.fst
            (Scheme.AffineZariskiSite.relativeGluingData
              (gradedStructureMap_coequifibered i.ker)).toBase i =
        χ ≫ (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered i.ker)).cover.f W →
      ∀ x : ↥(i.ker.ideal W ^ 1),
        let g := T.hom
        let m : (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) :=
          J₁.app (op T) c
        let m' := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
          (m ≫ (Scheme.Modules.pullbackObjUnitIso g).hom)
        let m'' := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
          (i.conormalObjIsoPullbackKer.inv ≫ m')
        let xI := i.ker.sectionMk (x : Γ(P, W.1))
          (by simpa only [Scheme.IdealSheafData.sections_eq_ideal, pow_one] using x.property)
        m''.app W.1 xI =
          T.left.presheaf.map (g ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op
            (χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x))))
    (h₂ : ∀ (T : Over U) (c : T ⟶ Over.mk i.normalConeToBase) (W : P.affineOpens)
      (χ : T.left ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded)),
      c.left ≫ e.hom.left ≫
          pullback.fst
            (Scheme.AffineZariskiSite.relativeGluingData
              (gradedStructureMap_coequifibered i.ker)).toBase i =
        χ ≫ (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered i.ker)).cover.f W →
      ∀ x : ↥(i.ker.ideal W ^ 1),
        let g := T.hom
        let m : (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) :=
          J₂.app (op T) c
        let m' := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
          (m ≫ (Scheme.Modules.pullbackObjUnitIso g).hom)
        let m'' := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
          (i.conormalObjIsoPullbackKer.inv ≫ m')
        let xI := i.ker.sectionMk (x : Γ(P, W.1))
          (by simpa only [Scheme.IdealSheafData.sections_eq_ideal, pow_one] using x.property)
        m''.app W.1 xI =
          T.left.presheaf.map (g ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op
            (χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x))))
    (T : Over U) (c : T ⟶ Over.mk i.normalConeToBase) :
    J₁.app (op T) c = J₂.app (op T) c := by
  set m₁ : (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) :=
    J₁.app (op T) c with hm₁
  set m₁' := (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _
    (m₁ ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom) with hm₁'
  set m₁'' := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
    (i.conormalObjIsoPullbackKer.inv ≫ m₁') with hm₁''
  set m₂ : (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) :=
    J₂.app (op T) c with hm₂
  set m₂' := (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _
    (m₂ ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom) with hm₂'
  set m₂'' := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
    (i.conormalObjIsoPullbackKer.inv ≫ m₂') with hm₂''
  -- Pulling a section back along an open immersion transposes to the pushforward
  -- structure algebra map, for every test scheme.
  have hSgen : ∀ (S : Over U) {S' : Scheme.{u}} (ι : S' ⟶ S.left)
      (hw : ι ≫ S.hom = (Over.mk (ι ≫ S.hom)).hom) (W : P.affineOpens)
      (s : Γ(S.left, S.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1))),
      ι.app (S.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)) s =
        ((Scheme.Modules.pushforward i).map
          (Scheme.Hom.pushforwardStructureAlgebraMap ι hw).hom.hom).app W.1 s := by
    intro S S' ι hw W s
    have h2 := CommMon.sectionsAlgHom_apply
      (f := Scheme.Hom.pushforwardStructureAlgebraMap ι hw) (U := i ⁻¹ᵁ W.1) s
    rw [Scheme.Modules.pushforward_map_app i
      (Scheme.Hom.pushforwardStructureAlgebraMap ι hw).hom.hom W.1]
    refine Eq.trans ?_ h2
    rw [Scheme.Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply ι hw (i ⁻¹ᵁ W.1) s,
      Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply
        (f := S.hom) (U := i ⁻¹ᵁ W.1) (x := s)]
    simp only [Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_symm_apply]
    exact (CategoryTheory.ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app ι) s).symm
  -- The two adjoints agree on ideal sections over affine opens of `P`:
  -- shrink to an affine chart `W''` of `P` and use the chart law on the
  -- corresponding open subscheme of the test scheme.
  have hsec : ∀ (W₀ : P.affineOpens) (x : ↥(i.ker.ideal W₀ ^ 1)),
      m₁''.app W₀.1 (i.ker.sectionMk (x : Γ(P, W₀.1))
        (by simpa only [Scheme.IdealSheafData.sections_eq_ideal, pow_one] using x.property)) =
      m₂''.app W₀.1 (i.ker.sectionMk (x : Γ(P, W₀.1))
        (by simpa only [Scheme.IdealSheafData.sections_eq_ideal, pow_one] using x.property)) := by
    intro W₀ x
    set xI := i.ker.sectionMk (x : Γ(P, W₀.1))
      (by simpa only [Scheme.IdealSheafData.sections_eq_ideal, pow_one] using x.property) with hxI
    refine TopCat.Presheaf.IsSheaf.section_ext
      ((Scheme.Modules.pushforward i).obj
        ((Scheme.Modules.pushforward T.hom).obj (𝟙_ T.left.Modules))).isSheaf (fun z hz => ?_)
    obtain ⟨W'', hW''aff, hzW'', hW''sub⟩ :=
      AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hz
    have hWle : W'' ≤ W₀.1 := hW''sub
    set W''aff : P.affineOpens := ⟨W'', hW''aff⟩ with hW''affdef
    refine ⟨W'', hWle, hzW'', ?_⟩
    -- the open subscheme of the test scheme over `W''`, and its chart map
    set O'' : T.left.Opens := T.hom ⁻¹ᵁ (i ⁻¹ᵁ W'') with hO''
    set T'' : Over U := Over.mk (O''.ι ≫ T.hom) with hT''
    set c'' : T'' ⟶ Over.mk i.normalConeToBase := Over.homMk O''.ι rfl ≫ c with hc''
    have hsubset : Set.range ⇑(O''.ι ≫ T.hom ≫ i) ⊆ Set.range ⇑W''.ι := by
      intro y hy
      obtain ⟨z, rfl⟩ := hy
      refine ⟨⟨(O''.ι ≫ T.hom ≫ i) z, ?_⟩, rfl⟩
      have hzmem : O''.ι z ∈ O'' := z.property
      exact hzmem
    set q : T''.left ⟶ W'' :=
      IsOpenImmersion.lift W''.ι (O''.ι ≫ T.hom ≫ i) hsubset with hqdef
    have hq : q ≫ W''.ι = O''.ι ≫ T.hom ≫ i :=
      IsOpenImmersion.lift_fac W''.ι (O''.ι ≫ T.hom ≫ i) hsubset
    have hcomm : q ≫ W''.ι =
        (c''.left ≫
          e.hom.left ≫
            pullback.fst
              (Scheme.AffineZariskiSite.relativeGluingData
                (gradedStructureMap_coequifibered i.ker)).toBase i) ≫
          (Scheme.AffineZariskiSite.relativeGluingData
            (gradedStructureMap_coequifibered i.ker)).toBase := by
      have hw1 : c''.left ≫ i.normalConeToBase = T''.hom := c''.w
      have hw2 : e.hom.left ≫
          pullback.snd
            (Scheme.AffineZariskiSite.relativeGluingData
              (gradedStructureMap_coequifibered i.ker)).toBase i =
        i.normalConeToBase :=
        e.hom.w
      have h1 : c''.left ≫
          e.hom.left ≫
            pullback.snd
              (Scheme.AffineZariskiSite.relativeGluingData
                (gradedStructureMap_coequifibered i.ker)).toBase i = T''.hom := by
        rw [hw2, hw1]
      rw [hq]
      calc O''.ι ≫ T.hom ≫ i
          = (c''.left ≫
              e.hom.left ≫
                pullback.snd
                  (Scheme.AffineZariskiSite.relativeGluingData
                    (gradedStructureMap_coequifibered i.ker)).toBase i) ≫ i := by
            rw [h1]; rfl
        _ = (c''.left ≫
              e.hom.left ≫
                pullback.fst
                  (Scheme.AffineZariskiSite.relativeGluingData
                    (gradedStructureMap_coequifibered i.ker)).toBase i) ≫
              (Scheme.AffineZariskiSite.relativeGluingData
                (gradedStructureMap_coequifibered i.ker)).toBase := by
            simp [Category.assoc, pullback.condition]
    set hW := Scheme.AffineZariskiSite.isPullback_relativeGluingData_cover
      (gradedStructureMap_coequifibered i.ker) W''aff with hhW
    set χ'' : T''.left ⟶ Spec (CommRingCat.of (i.ker.ideal W''aff).AssociatedGraded) :=
      hW.lift q (c''.left ≫
        e.hom.left ≫
          pullback.fst
            (Scheme.AffineZariskiSite.relativeGluingData
              (gradedStructureMap_coequifibered i.ker)).toBase i) hcomm with hχ''
    have hcχ : c''.left ≫
        e.hom.left ≫
          pullback.fst
            (Scheme.AffineZariskiSite.relativeGluingData
              (gradedStructureMap_coequifibered i.ker)).toBase i =
      χ'' ≫ (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).cover.f W''aff :=
      (hW.lift_snd q (c''.left ≫
        e.hom.left ≫
          pullback.fst
            (Scheme.AffineZariskiSite.relativeGluingData
              (gradedStructureMap_coequifibered i.ker)).toBase i) hcomm).symm
    -- the restricted ideal section and its chart-law values
    set xI'' : Γ(i.ker.sheaf, W'') :=
      i.ker.sheaf.presheaf.map (homOfLE hWle).op xI with hxI''
    set x'' : ↥(i.ker.ideal W''aff ^ 1) :=
      ⟨Scheme.Modules.Hom.app i.ker.sheafι W'' xI'', by
        have hmem := i.ker.sheafι_app_mem W'' xI''
        rw [i.ker.sections_eq_ideal W''aff] at hmem
        rwa [pow_one]⟩ with hx''
    have hxIeq : i.ker.sectionMk (x'' : Γ(P, W''))
        (by simpa only [Scheme.IdealSheafData.sections_eq_ideal, pow_one] using x''.property) =
      xI'' := i.ker.sectionMk_sheafι_app xI''
    have hchart₁ := h₁ T'' c'' W''aff χ'' hcχ x''
    have hchart₂ := h₂ T'' c'' W''aff χ'' hcχ x''
    dsimp only at hchart₁ hchart₂
    rw [hxIeq] at hchart₁ hchart₂
    -- pullback of adjoints along `O''.ι`, and injectivity of its sections map
    have hpiece₁ := aux_pullback_adjoint i J₁ O''.ι rfl c
    have hpiece₂ := aux_pullback_adjoint i J₂ O''.ι rfl c
    have hinj : Function.Injective ((O''.ι).app O'') := by
      intro s₁ s₂ hs
      have h1 := IsOpenImmersion.app_ΓIso_hom_apply O''.ι O'' s₁
      have h2 := IsOpenImmersion.app_ΓIso_hom_apply O''.ι O'' s₂
      rw [hs] at h1
      have hmap := h1.symm.trans h2
      have heq : (homOfLE (show Scheme.Hom.opensRange O''.ι ⊓ O'' ≤ O'' from inf_le_right)) =
          eqToHom (show Scheme.Hom.opensRange O''.ι ⊓ O'' = O'' by
            rw [Scheme.Opens.opensRange_ι, inf_idem]) :=
        Subsingleton.elim _ _
      erw [heq] at hmap
      have h3 := congrArg (T.left.presheaf.map
        (eqToHom (show Scheme.Hom.opensRange O''.ι ⊓ O'' = O'' by
          rw [Scheme.Opens.opensRange_ι, inf_idem]).symm).op) hmap
      simpa using h3
    -- conclude the restricted sections agree
    have hnat₁ : ((Scheme.Modules.pushforward i).obj
        ((Scheme.Modules.pushforward T.hom).obj (𝟙_ T.left.Modules))).presheaf.map
        (homOfLE hWle).op (m₁''.app W₀.1 xI) = m₁''.app W'' xI'' :=
      (PresheafOfModules.naturality_apply m₁''.val (homOfLE hWle).op xI).symm
    have hnat₂ : ((Scheme.Modules.pushforward i).obj
        ((Scheme.Modules.pushforward T.hom).obj (𝟙_ T.left.Modules))).presheaf.map
        (homOfLE hWle).op (m₂''.app W₀.1 xI) = m₂''.app W'' xI'' :=
      (PresheafOfModules.naturality_apply m₂''.val (homOfLE hWle).op xI).symm
    rw [hnat₁, hnat₂]
    have e₁ : (O''.ι).app O'' (m₁''.app W'' xI'') =
        ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
          (i.conormalObjIsoPullbackKer.inv ≫
            (Scheme.Modules.pullbackPushforwardAdjunction (Over.mk (O''.ι ≫ T.hom)).hom).homEquiv _ _
              (J₁.app (op (Over.mk (O''.ι ≫ T.hom))) (Over.homMk O''.ι rfl ≫ c) ≫
                (Scheme.Modules.pullbackObjUnitIso (Over.mk (O''.ι ≫ T.hom)).hom).hom))).app
          W''aff.1 xI'' := by
      rw [hSgen T O''.ι rfl W''aff (m₁''.app W'' xI''), hpiece₁]
      exact (ConcreteCategory.congr_hom
        (Scheme.Modules.Hom.comp_app m₁'' _) xI'').symm
    have e₂ : (O''.ι).app O'' (m₂''.app W'' xI'') =
        ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
          (i.conormalObjIsoPullbackKer.inv ≫
            (Scheme.Modules.pullbackPushforwardAdjunction (Over.mk (O''.ι ≫ T.hom)).hom).homEquiv _ _
              (J₂.app (op (Over.mk (O''.ι ≫ T.hom))) (Over.homMk O''.ι rfl ≫ c) ≫
                (Scheme.Modules.pullbackObjUnitIso (Over.mk (O''.ι ≫ T.hom)).hom).hom))).app
          W''aff.1 xI'' := by
      rw [hSgen T O''.ι rfl W''aff (m₂''.app W'' xI''), hpiece₂]
      exact (ConcreteCategory.congr_hom
        (Scheme.Modules.Hom.comp_app m₂'' _) xI'').symm
    apply hinj
    rw [e₁, e₂]
    exact hchart₁.trans hchart₂.symm
  -- from sections over affine opens to equality of adjoints, then of forms
  have hm'' : m₁'' = m₂'' := by
    apply Scheme.Modules.hom_ext
    intro V
    ext s
    refine TopCat.Presheaf.IsSheaf.section_ext
      ((Scheme.Modules.pushforward i).obj
        ((Scheme.Modules.pushforward T.hom).obj (𝟙_ T.left.Modules))).isSheaf (fun z hz => ?_)
    obtain ⟨W₀, hW₀aff, hzW₀, hW₀sub⟩ :=
      AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hz
    have hle : W₀ ≤ V := hW₀sub
    set W₀aff : P.affineOpens := ⟨W₀, hW₀aff⟩ with hW₀affdef
    refine ⟨W₀, hle, hzW₀, ?_⟩
    set sW : Γ(i.ker.sheaf, W₀) :=
      i.ker.sheaf.presheaf.map (homOfLE hle).op s with hsW
    set x₀ : ↥(i.ker.ideal W₀aff ^ 1) :=
      ⟨Scheme.Modules.Hom.app i.ker.sheafι W₀ sW, by
        have hmem := i.ker.sheafι_app_mem W₀ sW
        rw [i.ker.sections_eq_ideal W₀aff] at hmem
        rwa [pow_one]⟩ with hx₀
    have hxI0 : sW = i.ker.sectionMk (x₀ : Γ(P, W₀))
        (by simpa only [Scheme.IdealSheafData.sections_eq_ideal, pow_one] using x₀.property) :=
      (i.ker.sectionMk_sheafι_app sW).symm
    have e₁ : ((Scheme.Modules.pushforward i).obj
        ((Scheme.Modules.pushforward T.hom).obj (𝟙_ T.left.Modules))).presheaf.map
        (homOfLE hle).op (m₁''.app V s) =
      m₁''.app W₀ sW :=
      (PresheafOfModules.naturality_apply m₁''.val (homOfLE hle).op s).symm
    have e₂ : ((Scheme.Modules.pushforward i).obj
        ((Scheme.Modules.pushforward T.hom).obj (𝟙_ T.left.Modules))).presheaf.map
        (homOfLE hle).op (m₂''.app V s) =
      m₂''.app W₀ sW :=
      (PresheafOfModules.naturality_apply m₂''.val (homOfLE hle).op s).symm
    rw [e₁, e₂, hxI0]
    exact hsec W₀aff x₀
  have h1 : i.conormalObjIsoPullbackKer.inv ≫ m₁' =
      i.conormalObjIsoPullbackKer.inv ≫ m₂' :=
    (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ |>.injective hm''
  have hm' : m₁' = m₂' := by
    have : Epi i.conormalObjIsoPullbackKer.inv :=
      ⟨fun {Z} {g h} hg =>
        (Iso.hom_inv_id_assoc i.conormalObjIsoPullbackKer g).symm.trans
          ((congrArg _ hg).trans (Iso.hom_inv_id_assoc i.conormalObjIsoPullbackKer h))⟩
    exact (cancel_epi i.conormalObjIsoPullbackKer.inv).1 h1
  have hmm : m₁ ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom =
      m₂ ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom :=
    (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _ |>.injective hm'
  exact (cancel_mono (Scheme.Modules.pullbackObjUnitIso T.hom).hom).1 hmm

/-- A degree-one form is determined by the chart evaluation law for the chosen
comparison: two natural transformations satisfying the law agree at every point. -/
private theorem aux_chart_unique {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (J₁ J₂ : yoneda.obj (Over.mk i.normalConeToBase : Over U) ⟶
      LinearForms i.conormal.obj (UnitModule U))
    (h₁ : ∀ (T : Over U) (c : T ⟶ Over.mk i.normalConeToBase) (W : P.affineOpens)
      (χ : T.left ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded)),
      c.left ≫ (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
          pullback.fst
            (Scheme.AffineZariskiSite.relativeGluingData
              (gradedStructureMap_coequifibered i.ker)).toBase i =
        χ ≫ (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered i.ker)).cover.f W →
      ∀ x : ↥(i.ker.ideal W ^ 1),
        let g := T.hom
        let m : (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) :=
          J₁.app (op T) c
        let m' := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
          (m ≫ (Scheme.Modules.pullbackObjUnitIso g).hom)
        let m'' := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
          (i.conormalObjIsoPullbackKer.inv ≫ m')
        let xI := i.ker.sectionMk (x : Γ(P, W.1))
          (by simpa only [Scheme.IdealSheafData.sections_eq_ideal, pow_one] using x.property)
        m''.app W.1 xI =
          T.left.presheaf.map (g ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op
            (χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x))))
    (h₂ : ∀ (T : Over U) (c : T ⟶ Over.mk i.normalConeToBase) (W : P.affineOpens)
      (χ : T.left ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded)),
      c.left ≫ (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
          pullback.fst
            (Scheme.AffineZariskiSite.relativeGluingData
              (gradedStructureMap_coequifibered i.ker)).toBase i =
        χ ≫ (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered i.ker)).cover.f W →
      ∀ x : ↥(i.ker.ideal W ^ 1),
        let g := T.hom
        let m : (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) :=
          J₂.app (op T) c
        let m' := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
          (m ≫ (Scheme.Modules.pullbackObjUnitIso g).hom)
        let m'' := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
          (i.conormalObjIsoPullbackKer.inv ≫ m')
        let xI := i.ker.sectionMk (x : Γ(P, W.1))
          (by simpa only [Scheme.IdealSheafData.sections_eq_ideal, pow_one] using x.property)
        m''.app W.1 xI =
          T.left.presheaf.map (g ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op
            (χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x))))
    (T : Over U) (c : T ⟶ Over.mk i.normalConeToBase) :
    J₁.app (op T) c = J₂.app (op T) c :=
  normalConeDegreeOne_eq_of_chart_eval i
    (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)) J₁ J₂ h₁ h₂ T c

/-- The chart-defined degree-one map agrees with the native normal-sheaf embedding,
after transport from the chosen gluing isomorphism to the canonical one. -/
@[blueprint "normal_cone_degree_one_native_comparison"]
theorem normalConeDegreeOneNativeComparison {U P : Scheme.{u}} (i : U ⟶ P)
    [IsClosedImmersion i] (T : Over U) (c : T ⟶ Over.mk i.normalConeToBase) :
    let a := Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i) ≪≫
      (HodgeAtoms.normalConeAmbientGluingIso i).symm
    (normalConeDegreeOneEmbedding i
      (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i))).choose.app (op T) c =
      relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T
        (c ≫ a.hom ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv := by
  dsimp only
  set e0 := Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i) with he0
  set can := HodgeAtoms.normalConeAmbientGluingIso i with hcan
  set a := e0 ≪≫ can.symm with ha
  have hJ2app : ∀ (S : Over U) (d : S ⟶ Over.mk i.normalConeToBase),
      (yoneda.map a.hom ≫ normalConeCanonicalDegreeOne i).app (op S) d =
        (normalConeCanonicalDegreeOne i).app (op S) (d ≫ a.hom) := fun S d => rfl
  have h2 : ∀ (S : Over U) (d : S ⟶ Over.mk i.normalConeToBase) (W : P.affineOpens)
      (χ : S.left ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded)),
      d.left ≫ (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
          pullback.fst
            (Scheme.AffineZariskiSite.relativeGluingData
              (gradedStructureMap_coequifibered i.ker)).toBase i =
        χ ≫ (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered i.ker)).cover.f W →
      ∀ x : ↥(i.ker.ideal W ^ 1),
        let g := S.hom
        let m : (PB S).obj i.conormal.obj ⟶ (PB S).obj (UnitModule U) :=
          (yoneda.map a.hom ≫ normalConeCanonicalDegreeOne i).app (op S) d
        let m' := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
          (m ≫ (Scheme.Modules.pullbackObjUnitIso g).hom)
        let m'' := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
          (i.conormalObjIsoPullbackKer.inv ≫ m')
        let xI := i.ker.sectionMk (x : Γ(P, W.1))
          (by simpa only [Scheme.IdealSheafData.sections_eq_ideal, pow_one] using x.property)
        m''.app W.1 xI =
          S.left.presheaf.map (g ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op
            (χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x))) := by
    intro S d W χ hc x
    have hd : (d ≫ a.hom).left ≫ can.hom.left ≫
        pullback.fst
          (Scheme.AffineZariskiSite.relativeGluingData
            (gradedStructureMap_coequifibered i.ker)).toBase i =
      χ ≫ (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).cover.f W := by
      have hleft : (d ≫ a.hom).left ≫ can.hom.left = d.left ≫ e0.hom.left := by
        have hinv : can.inv.left ≫ can.hom.left = 𝟙 _ := by
          have h := congrArg Over.Hom.left (Iso.inv_hom_id can)
          simp
        simp only [ha, Iso.trans_hom, Iso.symm_hom, Over.comp_left, Category.assoc]
        rw [hinv, Category.comp_id]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.fst
          (Scheme.AffineZariskiSite.relativeGluingData
            (gradedStructureMap_coequifibered i.ker)).toBase i) hleft).trans
          ((Category.assoc _ _ _).trans hc))
    have hcanon := aux_canon_chart i S (d ≫ a.hom) W χ hd x
    dsimp only at hcanon ⊢
    rw [hJ2app]
    exact hcanon
  have key := aux_chart_unique i
    (normalConeDegreeOneEmbedding i e0).choose
    (yoneda.map a.hom ≫ normalConeCanonicalDegreeOne i)
    (normalConeDegreeOneEmbedding i e0).choose_spec.2 h2 T c
  rw [hJ2app, normalConeCanonicalDegreeOne_app] at key
  refine key.trans ?_
  exact congrArg (fun z => relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T z ≫
    (Scheme.Modules.pullbackObjUnitIso T.hom).inv) (Category.assoc _ _ _)

end HodgeAtoms.Stack
