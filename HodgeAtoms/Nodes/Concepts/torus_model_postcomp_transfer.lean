module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.ofModObj
public import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.gw_stable_map_finite_type_model
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act_api2.api
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_degree_locus_base_change
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny
import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling.finite_type_degree_locus_reindex_fiber_to_open
import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_fibre_degree

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj

universe u r

namespace HodgeAtoms

/-- A split torus over `Spec ℂ` is of finite type: locally of finite type (from locally of
finite presentation) and quasi-compact (affine, transported along the isomorphism). -/
private theorem torusModelPostcompTransfer_splitTorusFiniteType
    {Tg : Grp (Over (Spec (.of ℂ)))} (hT : IsSplitTorusOver Tg) :
    LocallyOfFiniteType Tg.X.hom ∧ QuasiCompact Tg.X.hom := by
  haveI : LocallyOfFinitePresentation Tg.X.hom := hT.locallyOfFinitePresentation
  refine ⟨inferInstance, ?_⟩
  obtain ⟨I, _, ⟨e⟩⟩ := hT
  let e' := (Grp.forget _ ⋙ Over.forget _).mapIso e
  have : IsIso e.hom.hom.hom.left := inferInstanceAs (IsIso e'.hom)
  rw [← Over.w e.hom.hom.hom]
  infer_instance

/-- Pullback along `a` commutes with postcomposition action, at objects, in pseudofunctor
form: restricting `act g x` along `a` is `act (a ≫ g)` of the restriction of `x`. -/
private theorem torusModelPostcompTransfer_pullbackActObj
    {S Ys : Scheme.{u}} {sYs : Ys ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}
    (A : TargetPresheafAction sYs 𝒢) (n : ℕ) {U' U : Over S} (a : U' ⟶ U)
    (g : 𝒢.obj (op U)) (x : MarkedMapObject sYs U.hom n) :
    ((markedMapSlicePseudofunctor sYs n).map a.op.toLoc).toFunctor.obj
        ((markedMapPostcompAct A n U g).obj x) =
      (markedMapPostcompAct A n U' (𝒢.map a.op g)).obj
        (((markedMapSlicePseudofunctor sYs n).map a.op.toLoc).toFunctor.obj x) :=
  Functor.congr_obj (markedMapPostcompAct_pullback A n a g) x

/-- The degree-`β` open does not change under postcomposition by a torus point: at every
complex point the fibre degree is unchanged by `markedMapFibreDegree_torusPostcompAct`. -/
private theorem torusModelPostcompTransfer_degreeOpenAct
    (Y : SmoothProjectiveComplexVariety)
    (Tg : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver Tg) [ModObj Tg.X Y.over]
    (n : ℕ) (B : Over (Spec (.of ℂ))) [LocallyOfFiniteType B.hom]
    (t : B ⟶ Tg.X)
    (x : ((markedMapSlicePseudofunctor Y.structureMap n).obj (LocallyDiscrete.mk (op B))))
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n B
        ((markedMapPostcompAct (TargetPresheafAction.ofModObj Tg Y.over) n B t).obj x) β =
      finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n B x β := by
  refine finiteTypeHomologicalDegreeOpen_eq_of_fiberDegree_eq Y.structureMap n B _ _ ?_ β
  intro s
  have hs := torusModelPostcompTransfer_pullbackActObj
    (TargetPresheafAction.ofModObj Tg Y.over) n s t x
  exact (congrArg (markedMapFibreDegree Y.scheme Y.structureMap n) hs).trans
    (markedMapFibreDegree_torusPostcompAct Y Tg hT n _ (s ≫ t))

/-- Comparison isomorphism for the transferred model: pulling back the universal
postcomposition along `phi'` and then along `pr1` agrees, via the original comparison
`theta`, with the postcomposed family restricted along `iota`. -/
private theorem torusModelPostcompTransfer_pullbackIso
    (Y : SmoothProjectiveComplexVariety)
    (Tg : Grp (Over (Spec (.of ℂ)))) [ModObj Tg.X Y.over] (n : ℕ)
    {B0 B1 U' T' : Over (Spec (.of ℂ))}
    (pr1 : T' ⟶ B1) (pr2 : T' ⟶ Tg.X) (phi' : B0 ⟶ T') (phi : B0 ⟶ B1)
    (iota : B0 ⟶ U') (g : U' ⟶ Tg.X)
    (hphi1 : phi' ≫ pr1 = phi) (hphi2 : phi' ≫ pr2 = iota ≫ g)
    (eta : ((markedMapSlicePseudofunctor Y.structureMap n).obj (LocallyDiscrete.mk (op B1))))
    (xi : MarkedMapObject Y.structureMap U'.hom n)
    (theta : ((markedMapSlicePseudofunctor Y.structureMap n).map phi.op.toLoc).toFunctor.obj eta ≅
      ((markedMapSlicePseudofunctor Y.structureMap n).map iota.op.toLoc).toFunctor.obj xi) :
    Nonempty (((markedMapSlicePseudofunctor Y.structureMap n).map phi'.op.toLoc).toFunctor.obj
        ((markedMapPostcompAct (TargetPresheafAction.ofModObj Tg Y.over) n T' pr2).obj
          (((markedMapSlicePseudofunctor Y.structureMap n).map pr1.op.toLoc).toFunctor.obj eta)) ≅
      ((markedMapSlicePseudofunctor Y.structureMap n).map iota.op.toLoc).toFunctor.obj
        ((markedMapPostcompAct (TargetPresheafAction.ofModObj Tg Y.over) n U' g).obj xi)) := by
  have stepA : ((markedMapSlicePseudofunctor Y.structureMap n).map phi'.op.toLoc).toFunctor.obj
        ((markedMapPostcompAct (TargetPresheafAction.ofModObj Tg Y.over) n T' pr2).obj
          (((markedMapSlicePseudofunctor Y.structureMap n).map pr1.op.toLoc).toFunctor.obj eta)) ≅
      (markedMapPostcompAct (TargetPresheafAction.ofModObj Tg Y.over) n B0 (phi' ≫ pr2)).obj
        (((markedMapSlicePseudofunctor Y.structureMap n).map phi'.op.toLoc).toFunctor.obj
          (((markedMapSlicePseudofunctor Y.structureMap n).map pr1.op.toLoc).toFunctor.obj eta)) :=
    eqToIso (torusModelPostcompTransfer_pullbackActObj
      (TargetPresheafAction.ofModObj Tg Y.over) n phi' pr2 _)
  have stepB : (markedMapPostcompAct (TargetPresheafAction.ofModObj Tg Y.over) n B0 (phi' ≫ pr2)).obj
        (((markedMapSlicePseudofunctor Y.structureMap n).map phi'.op.toLoc).toFunctor.obj
          (((markedMapSlicePseudofunctor Y.structureMap n).map pr1.op.toLoc).toFunctor.obj eta)) ≅
      (markedMapPostcompAct (TargetPresheafAction.ofModObj Tg Y.over) n B0 (phi' ≫ pr2)).obj
        (((markedMapSlicePseudofunctor Y.structureMap n).map (phi' ≫ pr1).op.toLoc).toFunctor.obj
          eta) :=
    (markedMapPostcompAct (TargetPresheafAction.ofModObj Tg Y.over) n B0 (phi' ≫ pr2)).mapIso
      ((markedMapPullComp Y.structureMap n pr1 phi').app eta).symm
  have ephi1 : (markedMapPull Y.structureMap n (phi' ≫ pr1)).obj eta =
      (markedMapPull Y.structureMap n phi).obj eta := by rw [hphi1]
  have stepC : (markedMapPostcompAct (TargetPresheafAction.ofModObj Tg Y.over) n B0 (phi' ≫ pr2)).obj
        (((markedMapSlicePseudofunctor Y.structureMap n).map (phi' ≫ pr1).op.toLoc).toFunctor.obj
          eta) ≅
      (markedMapPostcompAct (TargetPresheafAction.ofModObj Tg Y.over) n B0 (phi' ≫ pr2)).obj
        (((markedMapSlicePseudofunctor Y.structureMap n).map phi.op.toLoc).toFunctor.obj eta) :=
    (markedMapPostcompAct (TargetPresheafAction.ofModObj Tg Y.over) n B0 (phi' ≫ pr2)).mapIso
      (eqToIso ephi1)
  have ephi2 : (markedMapPostcompAct (TargetPresheafAction.ofModObj Tg Y.over) n B0 (phi' ≫ pr2)).obj
        (((markedMapSlicePseudofunctor Y.structureMap n).map phi.op.toLoc).toFunctor.obj eta) =
      (markedMapPostcompAct (TargetPresheafAction.ofModObj Tg Y.over) n B0 (iota ≫ g)).obj
        (((markedMapSlicePseudofunctor Y.structureMap n).map phi.op.toLoc).toFunctor.obj eta) :=
    congrArg (fun sec : B0 ⟶ Tg.X =>
      (markedMapPostcompAct (TargetPresheafAction.ofModObj Tg Y.over) n B0 sec).obj
        (((markedMapSlicePseudofunctor Y.structureMap n).map phi.op.toLoc).toFunctor.obj eta)) hphi2
  have stepD : (markedMapPostcompAct (TargetPresheafAction.ofModObj Tg Y.over) n B0 (phi' ≫ pr2)).obj
        (((markedMapSlicePseudofunctor Y.structureMap n).map phi.op.toLoc).toFunctor.obj eta) ≅
      (markedMapPostcompAct (TargetPresheafAction.ofModObj Tg Y.over) n B0 (iota ≫ g)).obj
        (((markedMapSlicePseudofunctor Y.structureMap n).map iota.op.toLoc).toFunctor.obj xi) :=
    (eqToIso ephi2) ≪≫
      (markedMapPostcompAct (TargetPresheafAction.ofModObj Tg Y.over) n B0 (iota ≫ g)).mapIso theta
  have stepE : (markedMapPostcompAct (TargetPresheafAction.ofModObj Tg Y.over) n B0 (iota ≫ g)).obj
        (((markedMapSlicePseudofunctor Y.structureMap n).map iota.op.toLoc).toFunctor.obj xi) ≅
      ((markedMapSlicePseudofunctor Y.structureMap n).map iota.op.toLoc).toFunctor.obj
        ((markedMapPostcompAct (TargetPresheafAction.ofModObj Tg Y.over) n U' g).obj xi) :=
    eqToIso (torusModelPostcompTransfer_pullbackActObj
      (TargetPresheafAction.ofModObj Tg Y.over) n iota g xi).symm
  exact ⟨stepA ≪≫ stepB ≪≫ stepC ≪≫ stepD ≪≫ stepE⟩

/-- Transfer of a finite-type model under postcomposition by a split-torus point:
for every affine chart of the base and every finite-type model of the original family
over that chart, there is a finite-type model of the postcomposed family over the same
chart (with model base the product of the original model base with the torus, mapped to
the chart by pairing the original model map with the torus point) contributing exactly
the same open subset to the descended degree locus. -/
@[blueprint "torus_model_postcomp_transfer"]
theorem torusModelPostcompTransfer
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : Over (Spec (.of ℂ))) (g : U ⟶ T.X)
    (ξ : MarkedMapObject Y.structureMap U.hom n)
    (W : U.left.Opens) (hW : IsAffineOpen W)
    (m : FiniteTypeModelData Y.structureMap n (Over.mk (W.ι ≫ U.hom))
      (((markedMapSlicePseudofunctor Y.structureMap n).map
        (Over.homMk W.ι rfl).op.toLoc).toFunctor.obj ξ)) :
    ∃ m' : FiniteTypeModelData Y.structureMap n (Over.mk (W.ι ≫ U.hom))
        (((markedMapSlicePseudofunctor Y.structureMap n).map
          (Over.homMk W.ι rfl).op.toLoc).toFunctor.obj
          ((markedMapPostcompAct (TargetPresheafAction.ofModObj T Y.over) n U g).obj ξ)),
      (letI := m.finiteType.1
       W.ι ''ᵁ (m.phi.left ⁻¹ᵁ
         finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n m.T m.eta β)) =
      (letI := m'.finiteType.1
       W.ι ''ᵁ (m'.phi.left ⁻¹ᵁ
         finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n m'.T m'.eta β)) := by
  have hTfin := torusModelPostcompTransfer_splitTorusFiniteType hT
  haveI : LocallyOfFiniteType T.X.hom := hTfin.1
  haveI : QuasiCompact T.X.hom := hTfin.2
  haveI : LocallyOfFiniteType m.T.hom := m.finiteType.1
  haveI : QuasiCompact m.T.hom := m.finiteType.2
  let Tprod : Over (Spec (.of ℂ)) := Over.mk (pullback.fst m.T.hom T.X.hom ≫ m.T.hom)
  haveI : LocallyOfFiniteType Tprod.hom := by
    show LocallyOfFiniteType (pullback.fst m.T.hom T.X.hom ≫ m.T.hom)
    infer_instance
  haveI : QuasiCompact Tprod.hom := by
    show QuasiCompact (pullback.fst m.T.hom T.X.hom ≫ m.T.hom)
    infer_instance
  let pr1 : Tprod ⟶ m.T := Over.homMk (pullback.fst m.T.hom T.X.hom) (by rfl)
  let pr2 : Tprod ⟶ T.X :=
    Over.homMk (pullback.snd m.T.hom T.X.hom) pullback.condition.symm
  have hlift : m.phi.left ≫ m.T.hom = (W.ι ≫ g.left) ≫ T.X.hom := by
    rw [Category.assoc, Over.w g]
    exact Over.w m.phi
  let phi' : (Over.mk (W.ι ≫ U.hom)) ⟶ Tprod :=
    Over.homMk (pullback.lift m.phi.left (W.ι ≫ g.left) hlift) (by
      show pullback.lift m.phi.left (W.ι ≫ g.left) hlift ≫
          (pullback.fst m.T.hom T.X.hom ≫ m.T.hom) = W.ι ≫ U.hom
      rw [← Category.assoc, pullback.lift_fst]
      exact Over.w m.phi)
  have hphi1 : phi' ≫ pr1 = m.phi := by
    apply Over.OverMorphism.ext
    exact pullback.lift_fst m.phi.left (W.ι ≫ g.left) hlift
  have hphi2 : phi' ≫ pr2 = (Over.homMk W.ι rfl) ≫ g := by
    apply Over.OverMorphism.ext
    exact pullback.lift_snd m.phi.left (W.ι ≫ g.left) hlift
  refine ⟨⟨Tprod, ⟨inferInstance, inferInstance⟩,
    (markedMapPostcompAct (TargetPresheafAction.ofModObj T Y.over) n Tprod pr2).obj
      (((markedMapSlicePseudofunctor Y.structureMap n).map pr1.op.toLoc).toFunctor.obj m.eta),
    phi', ?_⟩, ?_⟩
  · exact Classical.choice (torusModelPostcompTransfer_pullbackIso Y T n pr1 pr2 phi' m.phi
      (Over.homMk W.ι rfl) g hphi1 hphi2 m.eta ξ m.theta)
  · have key : phi'.left ⁻¹ᵁ
        finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n Tprod
          ((markedMapPostcompAct (TargetPresheafAction.ofModObj T Y.over) n Tprod pr2).obj
            (((markedMapSlicePseudofunctor Y.structureMap n).map pr1.op.toLoc).toFunctor.obj
              m.eta)) β =
        m.phi.left ⁻¹ᵁ
          finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n m.T m.eta β := by
      calc phi'.left ⁻¹ᵁ
            finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n Tprod
              ((markedMapPostcompAct (TargetPresheafAction.ofModObj T Y.over) n Tprod pr2).obj
                (((markedMapSlicePseudofunctor Y.structureMap n).map pr1.op.toLoc).toFunctor.obj
                  m.eta)) β
          = phi'.left ⁻¹ᵁ
              finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n Tprod
                (((markedMapSlicePseudofunctor Y.structureMap n).map pr1.op.toLoc).toFunctor.obj
                  m.eta) β :=
            congrArg _ (torusModelPostcompTransfer_degreeOpenAct Y T hT n Tprod pr2 _ β)
        _ = phi'.left ⁻¹ᵁ (pr1.left ⁻¹ᵁ
              finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n m.T m.eta β) :=
            congrArg _
              (finiteTypeHomologicalDegreeOpen_pullback Y.scheme Y.structureMap n m.T Tprod pr1
                m.eta β).1
        _ = (phi'.left ≫ pr1.left) ⁻¹ᵁ
              finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n m.T m.eta β :=
            (AlgebraicGeometry.Scheme.Hom.comp_preimage phi'.left pr1.left _).symm
        _ = m.phi.left ⁻¹ᵁ
              finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n m.T m.eta β := by
            rw [show phi'.left ≫ pr1.left = m.phi.left from congrArg Over.Hom.left hphi1]
    exact (congrArg (W.ι ''ᵁ ·) key).symm

end HodgeAtoms
