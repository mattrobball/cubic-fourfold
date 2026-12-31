module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.pullback_faces
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.scalar_cocycle

public section
open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

namespace HodgeAtoms
universe u

/-- Identifying the action map with the projection preserves the inverse
of the linearization up to heterogeneous equality. -/
theorem dmModulePullback_iso_trans_inv_heq {P X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    {p a : StackInGroupoids.Hom P X} (hs : a = p) (H : DifferentialStackModules X)
    (l : (dmModulePullback p hX hP).obj H ≅ (dmModulePullback a hX hP).obj H) :
    HEq l.inv (l ≪≫ (dmModulePullbackCongr hX hP hs).app H).inv := by
  subst a
  simp [dmModulePullbackCongr_def]

/-- A functor transporting scalar multiplication carries a scalar action
on the image of an endomorphism to the corresponding scalar action. -/
theorem pullback_scalar_of_action {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) {N : C}
    {α e : N ⟶ N} {s : 𝟙_ C ⟶ 𝟙_ C} {t : 𝟙_ D ⟶ 𝟙_ D}
    (ha : α ≫ e = e ≫ (λ_ N).inv ≫ (s ▷ N) ≫ (λ_ N).hom)
    (hs : F.map ((λ_ N).inv ≫ (s ▷ N) ≫ (λ_ N).hom) =
      (λ_ (F.obj N)).inv ≫ (t ▷ F.obj N) ≫ (λ_ (F.obj N)).hom) :
    F.map α ≫ F.map e = F.map e ≫
      (λ_ (F.obj N)).inv ≫ (t ▷ F.obj N) ≫ (λ_ (F.obj N)).hom := by
  rw [← F.map_comp, ha, F.map_comp, hs]

local notation "L(" p "," hX "," hD ")" => dmModulePullback p hX hD
local notation "scal(" a "," N ")" => Iso.inv (λ_ N) ≫ (a ▷ N) ≫ Iso.hom (λ_ N)

/-- Multiplicative face scalars on a detecting family give the inverse
cocycle on composite pullbacks. -/
theorem pullbackHom_inverse_cocycle_of_scalars {T D X : StackInGroupoids.{u}}
    (hT : IsDeligneMumford T) (hD : IsDeligneMumford D) (hX : IsDeligneMumford X)
    (p : StackInGroupoids.Hom D X) (m b r : StackInGroupoids.Hom T D)
    (hm : m ≫ₛ p = b ≫ₛ p) (hb : b ≫ₛ p = r ≫ₛ p)
    {H : DifferentialStackModules X}
    (α : L(p,hX,hD).obj H ≅ L(p,hX,hD).obj H)
    {I : Type*} (e : I → (H ⟶ H))
    (s : I → (𝟙_ (DifferentialStackModules D) ⟶ 𝟙_ (DifferentialStackModules D)))
    (a c : I → (𝟙_ (DifferentialStackModules T) ⟶ 𝟙_ (DifferentialStackModules T)))
    (ha : ∀ i, α.hom ≫ L(p,hX,hD).map (e i) =
      L(p,hX,hD).map (e i) ≫ scal(s i,L(p,hX,hD).obj H))
    (hd : ∀ f g : L(r,hD,hT).obj (L(p,hX,hD).obj H) ⟶ L(r,hD,hT).obj (L(p,hX,hD).obj H),
      (∀ i, f ≫ L(r,hD,hT).map (L(p,hX,hD).map (e i)) =
        g ≫ L(r,hD,hT).map (L(p,hX,hD).map (e i))) → f = g)
    (hr : ∀ i, L(r,hD,hT).map (scal(s i,L(p,hX,hD).obj H)) =
      scal(a i,L(r,hD,hT).obj (L(p,hX,hD).obj H)))
    (hB : ∀ i, L(b,hD,hT).map (scal(s i,L(p,hX,hD).obj H)) =
      scal(c i,L(b,hD,hT).obj (L(p,hX,hD).obj H)))
    (hM : ∀ i, L(m,hD,hT).map (scal(s i,L(p,hX,hD).obj H)) =
      scal(a i ≫ c i,L(m,hD,hT).obj (L(p,hX,hD).obj H))) :
    HEq (dmModulePullbackHom m hT hD hX α.inv)
      (dmModulePullbackHom b hT hD hX α.inv ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hT).obj H) hb) ≫
        dmModulePullbackHom r hT hD hX α.inv) := by
  refine pullbackHom_inverse_cocycle hT hD hX p m b r hm hb α ?_
  let M := dmModulePullback m hD hT
  let B := dmModulePullback b hD hT
  let R := dmModulePullback r hD hT
  let cm := dmModulePullbackComp m p hT hD hX
  let cb := dmModulePullbackComp b p hT hD hX
  let cr := dmModulePullbackComp r p hT hD hX
  let x := cr ≪≫ (dmModulePullbackCongr hX hT (hm.trans hb)).symm ≪≫ cm.symm
  let y := cr ≪≫ (dmModulePullbackCongr hX hT hb).symm ≪≫ cb.symm
  exact scalar_action_cocycle (fun i => L(p,hX,hD).map (e i)) α.hom R M B (x.app H) (y.app H)
    (fun i => (x.hom.naturality (e i)).symm) (fun i => (y.hom.naturality (e i)).symm)
    hd a c (fun i => pullback_scalar_of_action R (ha i) (hr i))
    (fun i => pullback_scalar_of_action B (ha i) (hB i))
    (fun i => pullback_scalar_of_action M (ha i) (hM i))

end HodgeAtoms
