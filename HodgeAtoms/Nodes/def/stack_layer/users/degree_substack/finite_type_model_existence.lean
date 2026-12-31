module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.gw_stable_map_finite_type_model
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.object_conditions_after_finite_type_refinement
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.def.stack_layer.users.degree_substack.finite_presentation_data_spreadout

/-! # Existence of finite-type models of genus-zero marked maps -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- Every genus-zero marked-map object over an arbitrary affine scheme `Spec A` over `Spec R`
(`A` any `R`-algebra) admits a finite-type model over `Spec R`. -/
@[blueprint "def.stack_layer.users.degree_substack.finite_type_model_existence"]
theorem exists_finite_type_model
    (R : Type u) [CommRing R]
    (Y : Scheme.{u}) (sY : Y ⟶ Spec (.of R))
    [IsIntegral Y] [ConnectedSpace Y] [Smooth sY] [IsGrothendieckProjective sY]
    (n : ℕ) (A : Type u) [CommRing A] [Algebra R A] :
    let U : Over (Spec (.of R)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))
    ∀ xi : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op U)),
      Nonempty (FiniteTypeModelData sY n U xi) := by
  intro U xi
  obtain ⟨A₀, hA₀, C₀, π₀, hproper, hflat, hlfp, hqc, hqs, x₀, hsection, f₀, hmapR, φ₀,
    hφcanonical, hφR, e, hebase, xU, hxUfst, hxUsnd, hex, hef⟩ :=
    finite_presentation_data_spreadout R Y sY n A xi
  obtain ⟨A₁, hA₁, hA₀₁, φ₁, hφ₁eq, hφ₁comp, η, e₁, he₁base, hx₁, hef₁, q, hqfst, hqsnd, eU,
    heUeq, heUbase, hxU₁, heUmap⟩ :=
    object_conditions_after_finite_type_refinement R Y sY n A xi A₀ hA₀ C₀ π₀ hproper hflat hlfp
      hqc hqs x₀ hsection f₀ hmapR φ₀ hφcanonical hφR e hebase xU hxUfst hxUsnd hex hef
  have hft : Algebra.FiniteType R A₁ := (Subalgebra.fg_iff_finiteType A₁).1 hA₁
  have hftType : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R A₁))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.2 hft)
  have hqc1 : QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap R A₁))) := inferInstance
  let phi : U ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A₁))) :=
    Over.homMk φ₁ (by simp only [U, Over.mk_hom, hφ₁eq, ← Spec.map_comp]; rfl)
  have hphiLeft : phi.left = φ₁ := rfl
  have hUhom : U.hom = Spec.map (CommRingCat.ofHom (algebraMap R A)) := rfl
  have hThom : (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A₁))) :
      Over (Spec (.of R))).hom = Spec.map (CommRingCat.ofHom (algebraMap R A₁)) := rfl
  let curveIso : ((markedMapPull sY n phi).obj η).of.obj.curve ≅ xi.of.obj.curve :=
    TauCeti.AlgebraicGeometry.PointedPrestableFamily.isoMk eU heUbase
      (fun i => by
        obtain ⟨xU₁, hxU₁fst, hxU₁snd, hxU₁e⟩ := hxU₁ i
        have hxU₁fst' : xU₁ ≫ CategoryTheory.Limits.pullback.fst η.of.obj.curve.toBase phi.left =
            phi.left ≫ η.of.obj.curve.marking i := hxU₁fst
        have hxU₁snd' : xU₁ ≫ CategoryTheory.Limits.pullback.snd η.of.obj.curve.toBase phi.left =
            𝟙 U.left := hxU₁snd
        rw [← hxU₁e]
        congr 1
        apply CategoryTheory.Limits.pullback.hom_ext
        · change (CategoryTheory.Limits.pullback.lift (phi.left ≫ η.of.obj.curve.marking i)
            (𝟙 _) (by simp) ≫
            CategoryTheory.Limits.pullback.fst η.of.obj.curve.toBase phi.left =
            xU₁ ≫ CategoryTheory.Limits.pullback.fst η.of.obj.curve.toBase phi.left)
          rw [CategoryTheory.Limits.pullback.lift_fst, hxU₁fst']
        · change (CategoryTheory.Limits.pullback.lift (phi.left ≫ η.of.obj.curve.marking i)
            (𝟙 _) (by simp) ≫
            CategoryTheory.Limits.pullback.snd η.of.obj.curve.toBase phi.left =
            xU₁ ≫ CategoryTheory.Limits.pullback.snd η.of.obj.curve.toBase phi.left)
          rw [CategoryTheory.Limits.pullback.lift_snd, hxU₁snd'])
  have heH : curveIso.hom.hom = eU.hom :=
    TauCeti.AlgebraicGeometry.PointedPrestableFamily.isoMk_hom_hom _ _ _
  have thetaPull : (markedMapPull sY n phi).obj η ≅ xi :=
    CategoryTheory.Core.isoMk
      (CategoryTheory.ObjectProperty.isoMk _
        (TauCeti.AlgebraicGeometry.PrestableMap.isoMk curveIso
          (by
            rw [heH]
            apply CategoryTheory.Limits.pullback.hom_ext
            · have heUmapR : eU.hom ≫ xi.of.obj.map ≫ CategoryTheory.Limits.pullback.fst sY U.hom =
                  CategoryTheory.Limits.pullback.fst η.of.obj.curve.toBase phi.left ≫
                    (η.of.obj.map ≫ CategoryTheory.Limits.pullback.fst sY
                      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A₁)))).hom) := heUmap
              have heUmapL : (eU.hom ≫ xi.of.obj.map) ≫ CategoryTheory.Limits.pullback.fst sY U.hom =
                  CategoryTheory.Limits.pullback.fst η.of.obj.curve.toBase phi.left ≫
                    (η.of.obj.map ≫ CategoryTheory.Limits.pullback.fst sY
                      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A₁)))).hom) :=
                (CategoryTheory.Category.assoc _ _ _).trans heUmapR
              have hpull : ((markedMapPull sY n phi).obj η).of.obj.map ≫
                    CategoryTheory.Limits.pullback.fst sY U.hom =
                  CategoryTheory.Limits.pullback.fst η.of.obj.curve.toBase phi.left ≫
                    (η.of.obj.map ≫ CategoryTheory.Limits.pullback.fst sY
                      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A₁)))).hom) := by
                change (CategoryTheory.Limits.pullback.lift (CategoryTheory.Limits.pullback.fst η.of.obj.curve.toBase phi.left ≫ η.of.obj.map)
                  (CategoryTheory.Limits.pullback.snd η.of.obj.curve.toBase phi.left) (by simp [η.of.obj.w, CategoryTheory.Limits.pullback.condition]) ≫
                    (CategoryTheory.Limits.pullback.map (CategoryTheory.Limits.pullback.snd sY (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A₁)))).hom) phi.left sY U.hom
                      (CategoryTheory.Limits.pullback.fst sY (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A₁)))).hom) (𝟙 U.left) (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A₁)))).hom (by simp [CategoryTheory.Limits.pullback.condition]) (by simp only [hphiLeft, U, Over.mk_hom, hφ₁eq, ← Spec.map_comp]; rfl) :
                      CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.snd sY (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A₁)))).hom) phi.left ⟶ CategoryTheory.Limits.pullback sY U.hom)) ≫ _ = _
                simp
              exact heUmapL.trans hpull.symm
            · have heUbase' : eU.hom ≫ xi.of.obj.curve.toBase =
                  CategoryTheory.Limits.pullback.snd η.of.obj.curve.toBase phi.left := heUbase
              have hSndR : eU.hom ≫ (xi.of.obj.map ≫ CategoryTheory.Limits.pullback.snd sY U.hom) =
                  CategoryTheory.Limits.pullback.snd η.of.obj.curve.toBase phi.left :=
                (congrArg (fun m => eU.hom ≫ m) xi.of.obj.w).trans heUbase'
              have hSndL : (eU.hom ≫ xi.of.obj.map) ≫ CategoryTheory.Limits.pullback.snd sY U.hom =
                  CategoryTheory.Limits.pullback.snd η.of.obj.curve.toBase phi.left :=
                (CategoryTheory.Category.assoc _ _ _).trans hSndR
              have hToBase : CategoryTheory.Limits.pullback.snd η.of.obj.curve.toBase phi.left =
                  ((markedMapPull sY n phi).obj η).of.obj.curve.toBase := rfl
              have hpullSnd : CategoryTheory.Limits.pullback.snd η.of.obj.curve.toBase phi.left =
                  ((markedMapPull sY n phi).obj η).of.obj.map ≫
                    CategoryTheory.Limits.pullback.snd sY U.hom :=
                hToBase.trans (((markedMapPull sY n phi).obj η).of.obj.w).symm
              exact hSndL.trans hpullSnd)))
  have theta : ((markedMapSlicePseudofunctor sY n).map phi.op.toLoc).toFunctor.obj η ≅ xi :=
    thetaPull
  exact ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A₁))), ⟨hftType, hqc1⟩, η, phi, theta⟩

end HodgeAtoms.Stack
